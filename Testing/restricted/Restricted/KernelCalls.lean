/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- What `decide` can answer; the call of nano's code; the way out of QEMU. -/
import Restricted.KernelInstr
import Box.Proof
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

theorem out_kind (x : List UInt8) : ∃ k a b : UInt64,
    (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧ _root_.m x = words [k, a, b] := by
  unfold _root_.m _root_.blk
  dsimp only
  repeat' split
  all_goals exact ⟨_, _, _, by decide, out_eq _ _ _ _⟩

theorem block_lt {u c rights act b o} (h : block u c rights act = .read b o ∨
    block u c rights act = .write b o) (r : ∀ x y, act x y = .read b o ∨ act x y = .write b o → x = b) :
    b < u.blocks := by
  unfold block at h
  split at h
  · rcases h with h | h <;> cases h
  rename_i lt
  split at h
  · rcases h with h | h <;> cases h
  split at h
  · rcases h with h | h <;> cases h
  rw [← r _ _ h]
  exact UInt64.not_le.1 lt

theorem asked_block (u : Setup) (c : Call) (b o : UInt64)
    (h : decideCall u c = .read b o ∨ decideCall u c = .write b o) : b < u.blocks := by
  unfold decideCall at h
  split at h
  · rcases h with h | h <;> cases h
  split at h
  · split at h
    · rcases h with h | h <;> cases h
    split at h
    · rcases h with h | h <;> cases h
    split at h <;> (rcases h with h | h <;> cases h)
  split at h
  · refine block_lt h (fun x y e => ?_)
    rcases e with e | e <;> cases e; rfl
  split at h
  · refine block_lt h (fun x y e => ?_)
    rcases e with e | e <;> cases e; rfl
  rcases h with h | h <;> cases h

/-- the three words that `decide` gives, and what the kernel may rely on -/
def Fine (u : Setup) (k a b : UInt64) : Prop :=
  k = 0 ∨ (k = 1 ∧ Within u a b) ∨ (k = 2 ∧ a < u.blocks ∧ Within u b 512) ∨
    (k = 3 ∧ a < u.blocks ∧ may u.write a ∧ Within u b 512) ∨ k = 4

theorem decided (u : Setup) (p : List UInt64) (hp : p.length = 50)
    (few : u.read.length + u.write.length < 2 ^ 32) :
    ∃ k a b, _root_.m (encode u p) = words [k, a, b] ∧ Fine u k a b := by
  obtain ⟨k, a, b, which, e⟩ := out_kind (encode u p)
  refine ⟨k, a, b, e, ?_⟩
  have d := program_decides u p hp few
  rw [e, ← out_eq (encode u p), decode_out] at d
  have win := decide_inside u (callIn p)
  rw [← d] at win
  rcases which with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · simp only [↓reduceIte] at d win
    exact .inr (.inl ⟨rfl, win⟩)
  · rw [if_neg (by decide), if_pos rfl] at d win
    exact .inr (.inr (.inl ⟨rfl, asked_block u _ _ _ (.inl d.symm), win⟩))
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at d win
    exact .inr (.inr (.inr (.inl ⟨rfl, asked_block u _ _ _ (.inr d.symm),
      (only_allowed u _).1 _ _ d.symm, win⟩)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem _root_.Restricted.Steps.snoc {k s t w} (h : Steps k s t) (one : StepTo t w) : Steps (k + 1) s w := by
  induction h with
  | nil _ => exact .cons one (.nil _)
  | cons f _ ih => exact .cons f (ih one)

/-- nano's code runs to its end, whatever is chosen on the way -/
theorem nano_until {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {x : Mc}
    {s s' : St} {k : Nat}
    (path : Steps k s s')
    (each : ∀ j t, j ≤ k → Steps j s t → (j = k → t = s') ∧
      (j < k → (∃ c, pc t = some c ∧ image.decide.toNat ≤ c.toNat ∧ c.toNat < image.decideEnd.toNat) ∧
        t.regs.get? .cur_privilege = some .Machine ∧ ∃ t', ∀ n w, try_step n w t = .ok false t'))
    (known : DecideKnown image → ∀ j t, j < k → Steps j s t → ClockSteps.Known t)
    (disk : ∀ n, ¬ may u.write n → x.disk n = d0 n)
    (next_ : G { x with s := s' }) : G { x with s := s } := by
  have all : ∀ d j t, k - j = d → j ≤ k → Steps j s t →
      G { x with s := t } := by
    intro d
    induction d with
    | zero =>
      intro j t e le way
      rw [(each j t le way).1 (by omega)]; exact next_
    | succ d ih =>
      intro j t e le way
      obtain ⟨⟨c, here, lo, hi⟩, machine, t', step⟩ := (each j t le way).2 (by omega)
      have no : ∀ a : BitVec 64, a.toNat < image.decide.toNat ∨ image.decideEnd.toNat ≤ a.toNat →
          ¬ atM t a := fun a out h => by
        have e : c = a := Option.some.inj (here.symm.trans h.1)
        subst e; omega
      have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM t a := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact no _ (by decide +kernel)
      have notrun := no image.run (by decide +kernel)
      have one : StepTo t t' := ⟨0, false, false, step 0 false⟩
      have next : ∃ y, Step image v blocks { x with s := t } y :=
        ⟨_, Step.cpu { x with s := t } t' one nd x.round (fun h => absurd h notrun) (fun _ => rfl)⟩
      have bd : (ip 27).toNat = 0x8000006c ∧ image.decide.toNat = 0x80000210 ∧
          image.run.toNat < image.decide.toNat ∧ image.stop.toNat < image.decide.toNat ∧
          image.killed.toNat < image.decide.toNat := by decide +kernel
      have arrive : c ≠ image.run ∧ c ≠ image.stop ∧ c ≠ image.killed := by
        refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at lo <;> omega
      refine hG _ ⟨disk, no _ (by decide +kernel), fun _ => next,
        not_back here (fun e => by rw [e] at lo; omega)⟩
        ⟨machine, c, here, by
          have e : image.decideEnd.toNat = 0x80001580 := by decide +kernel
          unfold Known; omega, fun n => absurd (by
          have e : image.decideEnd.toNat = 0x80001580 := by decide +kernel
          unfold Theirs; omega) n,
          fun _ _ h => known (h (by
          have e : image.decideEnd.toNat = 0x80001580 := by decide +kernel
          have e' : image.decide.toNat = 0x80000210 := by decide +kernel
          unfold InDecideText; omega)) j t (by omega) way,
          fun h => absurd h (by
          have e : image.decideEnd.toNat = 0x80001580 := by decide +kernel
          unfold InBoxText; omega)⟩
        (quiet_at here arrive) next fun y h => ?_
      cases h with
      | cpu s2 h2 _ round _ keeps =>
        obtain ⟨n2, w2, b2, e2⟩ := h2
        have q := (step n2 w2).symm.trans e2
        cases q
        rw [keeps notrun]
        exact ih (j + 1) t' (by omega) (by omega) (way.snoc one)
      | init _ at_ _ => exact absurd at_ (nd _ (by simp))
      | io _ at_ _ => exact absurd at_ (nd _ (by simp))
      | put _ at_ _ => exact absurd at_ (nd _ (by simp))
      | time user => exact absurd (user.symm.trans machine) (by simp)
  exact all k 0 s (by omega) (by omega) (.nil s)

/- Stores of ours leave the code where it is, and no byte is lost. -/

theorem code_low {c : Nat × BitVec 8} (h : c ∈ image.code) : 0x80000000 ≤ c.1 ∧ c.1 < 0x80100000 := by
  refine ⟨?_, code_below h⟩
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 h
  exact Nat.le_add_right _ _

theorem storeBytes_out : ∀ (l : List (BitVec 8)) (m : Bytes) (a x : Nat), x < a ∨ a + l.length ≤ x →
    (Proven.storeBytes m a l)[x]? = m[x]?
  | [], m, a, x, _ => by simp [Proven.storeBytes, Proven.writeCells]
  | v :: l, m, a, x, h => by
    show (Proven.writeCells (m.insert a v) (List.range' (a + 1) l.length) l)[x]? = _
    have := storeBytes_out l (m.insert a v) (a + 1) x (by simp at h; omega)
    unfold Proven.storeBytes at this
    rw [this, Std.ExtHashMap.getElem?_insert]
    have ne : a ≠ x := by simp at h; omega
    simp [ne]

theorem storeBytes_keeps : ∀ (l : List (BitVec 8)) (m : Bytes) (a x : Nat), (m[x]?).isSome = true →
    ((Proven.storeBytes m a l)[x]?).isSome = true
  | [], m, a, x, h => by simpa [Proven.storeBytes, Proven.writeCells] using h
  | v :: l, m, a, x, h => by
    show ((Proven.writeCells (m.insert a v) (List.range' (a + 1) l.length) l)[x]?).isSome = true
    have := storeBytes_keeps l (m.insert a v) (a + 1) x (by
      rw [Std.ExtHashMap.getElem?_insert]; split
      · rfl
      · exact h)
    exact this

theorem code_put8 {m : Bytes} (h : Code_ m) (a : Nat) (v : BitVec 64)
    (far : a + 8 ≤ 0x80000000 ∨ 0x80100000 ≤ a) : Code_ (put8 m a v) := fun c hc => by
  have := code_low hc
  rw [get_put8, if_neg (by omega)]; exact h c hc

theorem code_same {m m' : Bytes} (h : Code_ m)
    (same : ∀ a, 0x80000000 ≤ a → a < 0x80100000 → m'[a]? = m[a]?) : Code_ m' := fun c hc => by
  rw [same _ (code_low hc).1 (code_low hc).2]; exact h c hc

/-- the bytes that the kernel uses are there -/
def Ram (m : Bytes) : Prop := ∀ j, 0x80000000 ≤ j → j < 0x82000000 → (m[j]?).isSome = true

theorem ram_put8 {m : Bytes} (h : Ram m) (a : Nat) (v : BitVec 64) : Ram (put8 m a v) :=
  fun j h1 h2 => by
    rw [get_put8]; split
    · rfl
    · exact h j h1 h2

/- The end. -/

/-- the last instruction, which jumps to itself -/
structure Spin (u : Setup) (d0 : Disk) (c : Mc) : Prop where
  at_ : ∃ z x m, At_ z c.s 131 x m ∧ Code_ m
  disk : ∀ b, ¬ may u.write b → c.disk b = d0 b

/-- where every path leads safely -/
def Safe_ (u : Setup) (d0 : Disk) (c : Mc) : Prop := Check u d0 c ∨ Spin u d0 c

local macro "W" k:num d:ident : term =>
  `((⟨by decide +kernel, $d, rfl, by decide⟩ : Word_ $k _ _))

theorem spin_again {v blocks u d0} (c : Mc) (h : Spin u d0 c) :
    Good image v blocks u d0 c ∧ ∀ y, Step image v blocks c y →
      Until image v blocks (Good image v blocks u d0) (Safe_ u d0) y := by
  obtain ⟨z, x, m, h1, code⟩ := h.at_
  have d := i_jal h1 code (by decide) 0#5 0#21 (W 131 dec_0000006f) 131
    (by decide +kernel) (by decide +kernel)
  obtain ⟨t, st, a, kn⟩ := d
  have ne := ours_ne (k := 131) (by unfold Ours; omega)
  have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s a := fun a ha => by
    have e : ∀ b, ip 131 ≠ b → ¬ atM c.s b := fun b n at_ =>
      n (Option.some.inj (h1.here.symm.trans at_.1))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact e _ ne.1
    · exact e _ ne.2.1
    · exact e _ ne.2.2.1
  have notrun : ¬ atM c.s image.run := fun at_ =>
    ne.2.2.2.1 (Option.some.inj (h1.here.symm.trans at_.1))
  have nopanic : ¬ atM c.s image.panic := fun at_ =>
    ne.2.2.2.2.1 (Option.some.inj (h1.here.symm.trans at_.1))
  refine ⟨⟨h.disk, nopanic, fun _ => ⟨_, Step.cpu c t ⟨0, false, false, st⟩ nd c.round
    (fun h => absurd h notrun) (fun _ => rfl)⟩, not_back h1.here ne.2.2.2.2.2⟩, fun y hy => ?_⟩
  obtain ⟨round, e, _, keeps⟩ := only_next h1.own st nd hy
  rw [keeps notrun] at e
  subst e
  exact .here _ (.inr ⟨⟨z, _, _, a, code⟩, h.disk⟩)

/-- from `finish`: the exit status goes to QEMU's test device, and the kernel spins -/
theorem finish {v blocks u d0} {c : Mc} {z : St} {x m} (h : At_ z c.s 122 x m) (code : Code_ m)
    (disk : ∀ n, ¬ may u.write n → c.disk n = d0 n) :
    Until image v blocks (Good image v blocks u d0) (Safe_ u d0) c := by
  have ours : ∀ k, 122 ≤ k → k < 132 → Ours k := fun k a b => by unfold Ours; omega
  refine go h (ours 122 (by omega) (by omega)) disk
    (i_lui h code (by decide) 5#5 256#20 (W 122 dec_001002b7) 0x100000#64 (by decide +kernel))
    (fun s1 h1 => ?_)
  refine go h1 (ours 123 (by omega) (by omega)) disk
    (i_lui h1 code (by decide) 6#5 5#20 (W 123 dec_00005337) _ rfl) (fun s2 h2 => ?_)
  refine go h2 (ours 124 (by omega) (by omega)) disk
    (i_addiw h2 code (by decide) 6#5 6#5 1365#12 (W 124 dec_5553031b) _ rfl) (fun s3 h3 => ?_)
  /- the store, from instruction 130 -/
  have last : ∀ (c' : Mc) (y : Fin 32 → BitVec 64), c'.disk = c.disk → At_ z c'.s 130 y m →
      y 5 = 0x100000#64 → Until image v blocks (Good image v blocks u d0) (Safe_ u d0) c' := by
    intro c' y same h4 five
    have dk : ∀ n, ¬ may u.write n → c'.disk n = d0 n := fun n w => by rw [same]; exact disk n w
    refine go h4 (ours 130 (by omega) (by omega)) dk
      (i_mem h4 code (by decide) (W 130 dec_0062a023) (Proven.storeBytes m 0x100000
        [(y 6).extractLsb' 0 8, (y 6).extractLsb' 8 8, (y 6).extractLsb' 16 8,
          (y 6).extractLsb' 24 8]) (fun uu mm mh e => by
        have pmp : PmpFree uu 0x100000#64 4 (.Store .Data) := by
          rw [e]; exact free_next h4.own _ _ _ _ (by decide)
        have := exec_sw_exit mh 0#12 6#5 5#5 (by
          show xval uu.regs 5 + _ = _
          rw [e, next_x, h4.x, five]; decide +kernel) pmp
        have six : xval uu.regs (6#5 : BitVec 5).toFin = y 6 := by
          show xval uu.regs 6 = _
          rw [e, next_x, h4.x]
        have um : uu.mem = m := by rw [e]; exact h4.mem
        rwa [six, um] at this)
        (fun mm _ E t1 => ⟨E, .sw_exit 0#12 6#5 5#5 (by
          show xval (next c'.s (ip 130)).regs 5 + _ = _
          rw [next_x, h4.x, five]; decide +kernel) (free_next h4.own _ _ _ _ (by decide)) (.inr t1)
          (.inr t1), t1⟩)) (fun s5 h5 => ?_)
    refine .here _ (.inr ⟨⟨z, _, _, h5, code_same code (fun a a1 a2 => ?_)⟩, dk⟩)
    exact storeBytes_out _ _ _ _ (by simp; omega)
  have y0 : set (set (set x (5#5).toFin 0x100000#64) (6#5).toFin
      (sign_extend (m := 64) ((5#20 : BitVec 20) ++ (0#12 : BitVec 12)))) (6#5).toFin
      (sign_extend (m := 64) ((set (set x (5#5).toFin 0x100000#64) (6#5).toFin
        (sign_extend (m := 64) ((5#20 : BitVec 20) ++ (0#12 : BitVec 12))) (6#5).toFin +
        sign_extend (m := 64) (1365#12)).truncate 32)) 0 = 0#64 := by
    have : x 0 = 0#64 := (h.x 0).symm
    simp [Kernel.set, this]
  by_cases zero : x 10 = 0#64
  · refine go h3 (ours 125 (by omega) (by omega)) disk
      (i_taken h3 code 10#5 0#5 20#13 .BEQ (W 125 dec_00050a63) 130 (by decide +kernel)
        (by decide +kernel) (by
          show (_ == _) = true
          rw [show (0#5 : BitVec 5).toFin = (0 : Fin 32) from rfl, y0,
            show (10#5 : BitVec 5).toFin = (10 : Fin 32) from rfl]
          simp [Kernel.set, zero])) (fun s4 h4 => ?_)
    exact last _ _ rfl h4 (by simp [Kernel.set])
  · refine go h3 (ours 125 (by omega) (by omega)) disk
      (i_untaken h3 code (by decide) 10#5 0#5 20#13 .BEQ (W 125 dec_00050a63) (by decide +kernel)
        (by
          show (_ == _) = false
          rw [show (0#5 : BitVec 5).toFin = (0 : Fin 32) from rfl, y0,
            show (10#5 : BitVec 5).toFin = (10 : Fin 32) from rfl]
          simp [Kernel.set, zero])) (fun s4 h4 => ?_)
    refine go h4 (ours 126 (by omega) (by omega)) disk
      (i_slli h4 code (by decide) 10#5 10#5 16#6 (W 126 dec_01051513) _ rfl) (fun s5 h5 => ?_)
    refine go h5 (ours 127 (by omega) (by omega)) disk
      (i_lui h5 code (by decide) 6#5 3#20 (W 127 dec_00003337) _ rfl) (fun s6 h6 => ?_)
    refine go h6 (ours 128 (by omega) (by omega)) disk
      (i_addiw h6 code (by decide) 6#5 6#5 819#12 (W 128 dec_3333031b) _ rfl) (fun s7 h7 => ?_)
    refine go h7 (ours 129 (by omega) (by omega)) disk
      (i_or h7 code (by decide) 6#5 6#5 10#5 (W 129 dec_00a36333) _ rfl) (fun s8 h8 => ?_)
    exact last _ _ rfl h8 (by simp [Kernel.set])

end Restricted.Kernel
