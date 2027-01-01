/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Into the box, the program's run, and back. -/
import Restricted.KernelRound
import Restricted.WayJoin
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

set_option maxHeartbeats 0 in
theorem box_words : (kernelText.drop 1376).take 136 = boxCode := by decide +kernel

theorem box_there {s : St} (loaded : Loaded s) : CodeAt s.mem at_decideEnd.toNat := by
  intro k hk i hi
  rw [length_box] at hk
  have e : at_decideEnd.toNat = 0x80000000 + 4 * 1376 := by decide +kernel
  have w : kernelText[1376 + k]? = some (boxCode[k]'(by rw [length_box]; exact hk)) := by
    have g : ((kernelText.drop 1376).take 136)[k]? = boxCode[k]? :=
      congrArg (fun l => l[k]?) box_words
    have t : ((kernelText.drop 1376).take 136)[k]? = kernelText[1376 + k]? :=
      (List.getElem?_take_of_lt hk).trans List.getElem?_drop
    exact t.symm.trans (g.trans (List.getElem?_eq_getElem (by rw [length_box]; exact hk)))
  obtain ⟨lt, v⟩ := List.getElem?_eq_some_iff.1 w
  have len : textBytes.length = 4 * kernelText.length := bytes4_length _
  have j : 4 * (1376 + k) + i < textBytes.length := by omega
  have g := bytes4_get kernelText (1376 + k) i lt hi
  rw [v] at g
  have m := loaded (0x80000000 + (4 * (1376 + k) + i), textBytes[4 * (1376 + k) + i])
    (by exact List.mem_mapIdx.2 ⟨4 * (1376 + k) + i, j, rfl⟩)
  rw [e, show 0x80000000 + 4 * 1376 + 4 * k + i = 0x80000000 + (4 * (1376 + k) + i) by omega, m]
  exact (List.getElem?_eq_getElem j).symm.trans g

/-- the way down can start -/
theorem at_start_of_box {u : Setup} {d0 : Disk} {c : Mc} (t : Top u d0 c) {s' : St}
    (d : AtDown c.s s') :
    ∃ (a : A) (p : List UInt64) (v : Fin 32 → BitVec 64), p.length = 50 ∧
      Holds c.s 0x80100000 (encode u p) ∧
      MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64
        (p.getD 0 0).toBitVec v ∧ a.x = xval s'.regs ∧ a.mem = c.s.mem ∧
      a.m &&& keptMask = 0x0000000A00000000#64 ∧
      ∀ r, Kept r → a.rest r = c.s.regs.get? r := by
  obtain ⟨a, r, cfg, mpp, kept⟩ := t.rep
  obtain ⟨p, hp, input, even⟩ := t.input
  obtain ⟨m, mh⟩ := d.own.mach
  have keep : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mcause → q ≠ .mtval → ∀ v, c.s.regs.get? q = v →
      s'.regs.get? q = v :=
    fun q c1 c2 c3 c4 c5 c6 c7 v e => (d.frame q c1 c2 c3 c4 c5 c6 c7).trans e
  have me : m = a.m := by
    have e := keep .mstatus (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) _ r.1.mach.mstatus
    rw [mh.mstatus] at e
    exact Option.some.inj e
  subst me
  let a' : A := { a with pc := at_decideEnd, x := xval s'.regs, mem := c.s.mem, mcause := 0#64,
                         mtval := 0#64, minstret := 3#64 }
  have k := fun q (c1 : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment ∧ q ≠ .mcause ∧ q ≠ .mtval) =>
    keep q c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2.1 c1.2.2.2.2.2.2
  have rep : Rep s' a' :=
    ⟨{ rest := fun q kq => k q ⟨kq.not_x, (kq.ne .PC (by decide)), (kq.ne .nextPC (by decide)), (kq.ne .minstret (by decide)), (kq.ne .minstret_increment (by decide)), (kq.ne .mcause (by decide)), (kq.ne .mtval (by decide))⟩ _ (r.1.rest q kq)
       mach := mh, x := fun _ => rfl, mem := d.mem
       mscratch := k _ (by decide) _ r.1.mscratch
       mtvec := k _ (by decide) _ r.1.mtvec
       medeleg := k _ (by decide) _ r.1.medeleg
       mideleg := k _ (by decide) _ r.1.mideleg
       satp := k _ (by decide) _ r.1.satp
       senvcfg := k _ (by decide) _ r.1.senvcfg
       mepc := k _ (by decide) _ r.1.mepc
       mcause := d.mcause
       mtval := d.mtval
       mtime := k _ (by decide) _ r.1.mtime
       mtimecmp := k _ (by decide) _ r.1.mtimecmp
       cfg := k _ (by decide) _ r.1.cfg
       pa := k _ (by decide) _ r.1.pa
       menvcfg := k _ (by decide) _ r.1.menvcfg
       tlb := k _ (by decide) _ r.1.tlb
       mip := k _ (by decide) _ r.1.mip
       mie := k _ (by decide) _ r.1.mie
       mcounteren := k _ (by decide) _ r.1.mcounteren
       minstret := d.minstret
       nextPC := d.own.npc }, d.here.1⟩
  have B : at_decideEnd.toNat = 0x80001580 := by decide +kernel
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have w0 : Word c.s.mem at_P.toNat (p.getD 0 0).toBitVec := by
    rw [P]; exact reg_word hp input 0 (by decide)
  have words : ∀ i : Fin 32, 1 ≤ i.val → i.val < 32 →
      Word c.s.mem (at_P + BitVec.ofNat 64 (8 * i.val)).toNat (p.getD i.val 0).toBitVec := by
    intro i _ h
    have e : (at_P + BitVec.ofNat 64 (8 * i.val)).toNat = 0x80100028 + 8 * i.val := by
      rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
    rw [e]; exact reg_word hp input i.val (by omega)
  refine ⟨a', p, fun i => if i = 0 then 0#64 else (p.getD i.val 0).toBitVec, hp, input, ?_, rfl, rfl, kept, fun q kq => (r.1.rest q kq).symm⟩
  exact
    { rep := rep
      base := ⟨by rw [B], by rw [B]; decide, by rw [B, length_box]; decide⟩
      code := box_there t.loaded
      pc := by
        show at_decideEnd = BitVec.ofNat 64 at_decideEnd.toNat
        exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))
      area := ⟨by rw [P], by rw [P]; decide, by rw [P]; decide, Or.inl (by rw [P]; decide),
        Or.inr (by rw [B, P, length_box]; decide)⟩
      a0 := d.a0
      a1 := d.a1
      a2 := d.a2
      lo4 := by decide
      hi4 := by decide
      lt := by decide
      hi32 := by decide
      codeOut := Or.inl (by rw [B, length_box]; decide)
      off := cfg
      mpp := mpp
      word := w0
      pc02 := by
        show (p.getD 0 0).toBitVec.toNat % 2 = 0
        exact even
      words := fun i h1 h2 => by
        have ne : i ≠ 0 := fun e => by subst e; cases h1
        show Word c.s.mem _ (if i = 0 then 0#64 else (p.getD i.val 0).toBitVec)
        rw [if_neg ne]; exact words i h1 h2
      v0 := rfl
      away := ⟨Or.inr (by decide), Or.inr (by decide), fun b e => by
        rw [mh.htif] at e; cases e⟩ }

/-- the states of box.S, one after the other -/
theorem via_gen {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {n : Nat} {s s'' : St}
    (way : Via at_decideEnd.toNat n s s'') (x : Mc) (disk : ∀ b, ¬ may u.write b → x.disk b = d0 b)
    (next_ : G { x with s := s'' }) : G { x with s := s } := by
  induction way with
  | nil s => exact next_
  | @cons k s t w here one _ ih =>
    obtain ⟨⟨priv, hart, inh, icfg⟩, j, hj, pc⟩ := here
    have B : at_decideEnd.toNat = 0x80001580 := by decide +kernel
    have where_ : (BitVec.ofNat 64 (at_decideEnd.toNat + 4 * j)).toNat = 0x80001580 + 4 * j := by
      rw [BitVec.toNat_ofNat, B]; omega
    have no : ∀ d : BitVec 64, d.toNat < 0x80001580 ∨ 0x800017a0 ≤ d.toNat → ¬ atM s d := by
      intro d out h
      have e : BitVec.ofNat 64 (at_decideEnd.toNat + 4 * j) = d :=
        Option.some.inj (pc.symm.trans h.1)
      rw [← e, where_] at out; omega
    have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM s d := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact no _ (by decide +kernel)
    have notrun := no image.run (by decide +kernel)
    obtain ⟨n', w', b, e⟩ := one.step
    have e0 : try_step 0 false s = .ok b t :=
      (try_step_any s priv hart inh icfg n' w').symm.trans e
    have more : ∃ y, Step image v blocks { x with s := s } y := ⟨_, Step.cpu { x with s := s } t
      ⟨n', w', b, e⟩ nd x.round (fun h => absurd h notrun) (fun _ => rfl)⟩
    refine hG _ ⟨disk, no _ (by decide +kernel), fun _ => more,
      not_back pc (fun e => by
        have b : (ip 27).toNat = 0x8000006c := by decide +kernel
        rw [e, b] at where_; omega)⟩
      ⟨priv, _, pc, by unfold Known; omega, fun n => absurd (by unfold Theirs; omega) n,
        fun n => absurd (by unfold InBoxText; omega) n, fun _ => ⟨t, by rw [boxAt, ← B]; exact one⟩⟩ (fun a => by
        rcases a with a | a | a <;> exact absurd a (no _ (by decide +kernel)))
      more (fun y h => ?_)
    cases h with
    | cpu s2 h2 _ round _ keeps =>
      obtain ⟨n2, w2, b2, e2⟩ := h2
      have e3 := (try_step_any s priv hart inh icfg n2 w2).symm.trans e2
      rw [e0] at e3
      cases e3
      rw [keeps notrun]
      exact ih next_
    | init _ at_ _ => exact absurd at_ (nd _ (by simp))
    | io _ at_ _ => exact absurd at_ (nd _ (by simp))
    | put _ at_ _ => exact absurd at_ (nd _ (by simp))
    | time user => exact absurd (user.symm.trans priv) (by simp)

theorem via_until {v blocks u d0} {P : Mc → Prop} {n : Nat} {s s'' : St}
    (way : Via at_decideEnd.toNat n s s'') (x : Mc) (disk : ∀ b, ¬ may u.write b → x.disk b = d0 b)
    (next_ : Until image v blocks (Good image v blocks u d0) P { x with s := s'' }) :
    Until image v blocks (Good image v blocks u d0) P { x with s := s } :=
  via_gen closed_until way x disk next_

/- The 8 bytes at an address, as a word. -/
def byteAt (m : Bytes) (a : Nat) : BitVec 8 := (m[a]?).getD 0

def wordAt (m : Bytes) (a : Nat) : UInt64 :=
  UInt64.ofBitVec (byteAt m (a + 7) ++ byteAt m (a + 6) ++ byteAt m (a + 5) ++ byteAt m (a + 4) ++
    byteAt m (a + 3) ++ byteAt m (a + 2) ++ byteAt m (a + 1) ++ byteAt m a)

theorem wordAt_byte (m : Bytes) (a k : Nat) (h : k < 8) :
    (wordAt m a).toBitVec.extractLsb' (8 * k) 8 = byteAt m (a + k) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  unfold wordAt
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (discharger := omega) only [UInt64.toBitVec_ofBitVec, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.mul_zero, Nat.add_zero,
      Nat.reduceMul, Nat.reduceSub]

theorem wordAt_word {m : Bytes} {a : Nat} {v : BitVec 64} (h : Word m a v) :
    (wordAt m a).toBitVec = v := by
  have g : ∀ k < 8, byteAt m (a + k) = v.extractLsb' (8 * k) 8 := fun k hk => by
    unfold byteAt; rw [h k hk]; rfl
  have z : byteAt m a = v.extractLsb' 0 8 := g 0 (by decide)
  unfold wordAt
  simp only [g 7 (by decide), g 6 (by decide), g 5 (by decide), g 4 (by decide), g 3 (by decide),
    g 2 (by decide), g 1 (by decide), z]
  exact bytes8 v

theorem encode_split (u : Setup) (p : List UInt64) : encode u p =
    words [u.start, u.length, u.blocks, u.read.length.toUInt64, u.write.length.toUInt64] ++
      words p ++ words (pairs u.read ++ pairs u.write) := by
  simp [encode, words]

/-- the input of `decide` after the box: as before, but for the saved registers -/
theorem input_after {u : Setup} (fit : Fits image u) {old z : Bytes} {p : List UInt64}
    (hp : p.length = 50)
    (before : ∀ (i : Nat) (h : i < (encode u p).length),
      old[0x80100000 + i]? = some ((encode u p)[i]).toBitVec)
    (same : ∀ a, 0x80100000 ≤ a → a < 0x801001d8 → a < 0x80100028 ∨ 0x801001b8 ≤ a →
      z[a]? = old[a]?)
    (there : ∀ j < 400, (z[0x80100028 + j]?).isSome = true) :
    ∀ (i : Nat) (h : i < (encode u ((List.range 50).map fun j => wordAt z (0x80100028 + 8 * j))).length),
      z[0x80100000 + i]? =
        some ((encode u ((List.range 50).map fun j => wordAt z (0x80100028 + 8 * j)))[i]).toBitVec := by
  intro i hi
  generalize hq : ((List.range 50).map fun j => wordAt z (0x80100028 + 8 * j)) = q at hi ⊢
  have ql : q.length = 50 := by rw [← hq]; simp
  have len := encode_length u q ql fit
  have len' := encode_length u p hp fit
  by_cases out : i < 40 ∨ 440 ≤ i
  · rw [same _ (by omega) (by omega) (by omega), before i (by omega)]
    have head : (words [u.start, u.length, u.blocks, u.read.length.toUInt64,
        u.write.length.toUInt64]).length = 40 := rfl
    have g : (encode u p)[i]? = (encode u q)[i]? := by
      rw [encode_split, encode_split]
      exact middle _ _ _ _ i (by rw [words_length, words_length, hp, ql])
        (by rw [head, words_length, hp]; omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at g
    rw [Option.some.inj g]
  · obtain ⟨j, k, hk, e⟩ : ∃ j k, k < 8 ∧ i = 8 * (5 + j) + k :=
      ⟨i / 8 - 5, i % 8, by omega, by omega⟩
    have hj : j < 50 := by omega
    have g := words_get (inWords u q) (5 + j) k (by
      have := fit.count
      simp [inWords, pairs_length, ql]; omega) hk
    have w : (inWords u q)[5 + j]? = some (wordAt z (0x80100028 + 8 * j)) := by
      rw [inWords_reg u q ql j hj, ← hq]
      simp [List.getD_eq_getElem?_getD, hj]
    obtain ⟨_, w'⟩ := List.getElem?_eq_some_iff.1 w
    rw [w', ← encode_words, ← e] at g
    obtain ⟨_, g'⟩ := List.getElem?_eq_some_iff.1 g
    have g'' : (encode u q)[i]'hi = (le8 (wordAt z (0x80100028 + 8 * j)))[k]'(by
        simpa [le8] using hk) := g'
    rw [g'', le8_bits _ _ hk, wordAt_byte _ _ _ hk]
    have t := there (8 * j + k) (by omega)
    rw [show 0x80100000 + i = 0x80100028 + 8 * j + k by omega]
    rw [show 0x80100028 + (8 * j + k) = 0x80100028 + 8 * j + k by omega] at t
    unfold byteAt
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 t
    rw [eb]; rfl

theorem clocked_other (s : St) (a b c d : BitVec 64) (r : Register) (h1 : r ≠ .mtime)
    (h2 : r ≠ .mcycle) (h3 : r ≠ .mip) (h4 : r ≠ .mtimecmp) : (clocked s a b c d).regs.get? r = s.regs.get? r := by
  unfold clocked
  rw [get_put _ _ _ _ (Ne.symm h4), get_put _ _ _ _ (Ne.symm h3), get_put _ _ _ _ (Ne.symm h2), get_put _ _ _ _ (Ne.symm h1)]

theorem clocked_present (s : St) (a b c d : BitVec 64) :
    Restricted.Present s (clocked s a b c d) :=
  fun r h => Restricted.Present.insert _ .mtimecmp d r (Restricted.Present.insert _ .mip c r
    (Restricted.Present.insert _ .mcycle b r (Restricted.Present.insert s .mtime a r h)))

/-- time passing keeps all that the way back needs -/
theorem _root_.Restricted.Ran.time {lo hi : Nat} {t u : St} (r : Ran lo hi t u)
    (a b c d : BitVec 64) : Ran lo hi t (clocked u a b c d) := by
  have g := clocked_other u a b c d
  exact
    { user := (g _ (by decide) (by decide) (by decide) (by decide)).trans r.user
      rights := r.rights.trans ⟨fun q h => g q (by rintro rfl; simp [rightsRegs] at h)
        (by rintro rfl; simp [rightsRegs] at h) (by rintro rfl; simp [rightsRegs] at h)
        (by rintro rfl; simp [rightsRegs] at h),
        congrArg _ (g _ (by decide) (by decide) (by decide) (by decide))⟩
      noMPRV := fun m h => r.noMPRV m ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans h)
      confined := r.confined.move (g _ (by decide) (by decide) (by decide) (by decide))
        (g _ (by decide) (by decide) (by decide) (by decide))
      outside := r.outside
      present := fun q h => clocked_present u a b c d q (r.present q h)
      noLoss := r.noLoss
      away := ⟨r.away.1, r.away.2.1, fun q hq =>
        r.away.2.2 q ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans hq)⟩ }

/-- the program runs -/
structure InUser (u : Setup) (d0 : Disk) (c : Mc) : Prop where
  way : ∃ t lo hi, Ran lo hi t c.s ∧ ∀ x w, Ran lo hi t x → StepTo x w →
    w.regs.get? .cur_privilege ≠ some .User →
    ∃ z, Via at_decideEnd.toNat 58 w z ∧ Trapped u z ∧
      (∀ r, r ∉ upWrites → z.regs.get? r = w.regs.get? r) ∧
      /- what the way up leaves: the program's registers saved at `P`, the cause in a0 -/
      ∀ cause mepc mtval, w.regs.get? .mcause = some cause → w.regs.get? .mepc = some mepc →
        w.regs.get? .mtval = some mtval →
        z.mem = saveProg w.mem at_P (xval w.regs) mepc cause mtval ∧ xval z.regs 10 = cause
  disk : ∀ b, ¬ may u.write b → c.disk b = d0 b

/-- where every path leads safely: the top of the loop, or the program running -/
def Check (u : Setup) (d0 : Disk) (c : Mc) : Prop := Top u d0 c ∨ InUser u d0 c

/-- from the first instruction of box.S: 78 of them, and the program runs -/
theorem into_box_gen [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v blocks u d0}
    {G : Mc → Prop} (hG : Closed v blocks u d0 G) {c : Mc}
    (top : Top u d0 c) (fit : Fits image u) {s' : St} (d : AtDown c.s s') (x : Mc)
    (disk : ∀ b, ¬ may u.write b → x.disk b = d0 b)
    (done : ∀ y : Mc, InUser u d0 y → (∀ r, Kept r → y.s.regs.get? r = c.s.regs.get? r) →
      y.disk = x.disk → y.out = x.out → y.round = x.round →
      /- how it was entered: from `a`, with the registers `w`, at `pc0` -/
      (∃ a w pc0, MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 w ∧
        Entered y.s a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 ∧
        (∀ j, xval y.s.regs j = w j) ∧ a.mem = c.s.mem ∧ Ran 0x80400000 0x80410000 y.s y.s) →
      G y) :
    G { x with s := s' } := by
  obtain ⟨a, p, vals, hp, input, start, ax, am, kept, restc⟩ := at_start_of_box top d
  have ra : a.x 1 = ip 27 := by rw [ax]; exact d.ra
  obtain ⟨t, down, box, _, xs, entered, ⟨away, noMPRV, region⟩, next⟩ :=
    box_trip_via start (by rw [ra]; decide +kernel)
  refine via_gen hG down x disk (done _ ⟨⟨t, _, _, .refl box.user noMPRV region away, ?_⟩, disk⟩
    (fun r kr => (entered.rest r kr).trans (restc r kr)) rfl rfl rfl
    ⟨a, vals, _, start, entered, xs, am, .refl box.user noMPRV region away⟩)
  intro y w run one left
  obtain ⟨z, a', noLoss, up, rz, pc, saved, _, _, msk, priv, closed, mpp, words_, outside, how, stay⟩ :=
    next y w run one left
  refine ⟨z, up, ?_, stay, fun cause mepc mtval c1 e1 t1 =>
    ⟨rz.1.mem.trans (how cause mepc mtval c1 e1 t1).1,
      (rz.1.x 10).trans (how cause mepc mtval c1 e1 t1).2⟩⟩
  have zm : z.mem = a'.mem := rz.1.mem
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have lo : (0x80400000#64 : BitVec 64).toNat = 0x80400000 := rfl
  have keeps8 : ∀ (mm : Bytes) (k : Nat) v' (j : Nat), (mm[j]?).isSome = true →
      ((put8 mm k v')[j]?).isSome = true := fun mm k v' j h => by
    rw [get_put8]; split
    · rfl
    · exact h
  have tm : t.mem = saveOurs a.mem at_P a.x := entered.mem
  have ram : Present z 0x80000000 0x82000000 := fun j h1 h2 => by
    rw [zm, ← zm]
    refine noLoss j ?_
    rw [tm]
    unfold saveOurs
    repeat' apply keeps8
    rw [am]; exact top.ram j h1 h2
  have same : ∀ j, (j < 0x80400000 ∨ 0x80410000 ≤ j) → (j < 0x80100028 ∨ 0x801001b8 ≤ j) →
      z.mem[j]? = c.s.mem[j]? := fun j h1 h2 => by
    rw [zm, outside j (by rw [lo]; exact h1) (by rw [P]; omega), tm, ← am]
    have far : ∀ (mm : Bytes) (n : Nat) (v' : BitVec 64), n + 8 ≤ 400 →
        (put8 mm (at_P + BitVec.ofNat 64 n).toNat v')[j]? = mm[j]? := fun mm n v' hn => by
      have e : (at_P + BitVec.ofNat 64 n).toNat = 0x80100028 + n := by
        rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
      rw [get_put8, if_neg (by omega)]
    unfold saveOurs
    simp (discharger := decide) only [far]
  have loaded : Loaded z := fun q hq => by
    have := code_below hq
    rw [same q.1 (.inl (by omega)) (.inl (by omega))]
    exact top.loaded q hq
  have own : Own z := ⟨⟨a'.m, rz.1.mach⟩, ⟨a'.cfg, rz.1.cfg, closed⟩, ⟨a'.pa, rz.1.pa⟩, rz.1.nextPC⟩
  refine
    { own := own
      here := ⟨show z.regs.get? .PC = some (ip 27) by rw [rz.2, pc, ra], priv⟩
      s0 := by
        show xval z.regs 8 = at_P
        rw [rz.1.x 8, saved 8 288 (by simp), ax]; exact d.s0
      rep := ⟨a', rz, closed, by
        have m0 : _get_Mstatus_MPP (a'.m &&& 18446744073709551607#64) = _get_Mstatus_MPP a'.m := by
          unfold _get_Mstatus_MPP Sail.BitVec.extractLsb
          ext i hi
          simp
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp
        rw [m0]; exact mpp, msk.trans kept⟩
      loaded := loaded
      input := ?_
      ram := ram }
  refine ⟨(List.range 50).map fun j => wordAt z.mem (0x80100028 + 8 * j), by simp, ?_, ?_⟩
  · refine input_after fit hp (old := c.s.mem) input (fun j h1 h2 h3 => ?_)
      (fun j hj => ram _ (by omega) (by omega))
    exact same j (.inl (by omega)) h3
  · obtain ⟨cause, mepc, mtval, _, _, _, w_⟩ := words_
    have w0 := w_ 0 (Sail.BitVec.update mepc 0 0#1) (by simp [progWords])
    have e : (at_P + BitVec.ofNat 64 0).toNat = 0x80100028 := by
      rw [BitVec.add_zero]; exact P
    rw [e, ← zm] at w0
    have q : ((List.range 50).map fun j => wordAt z.mem (0x80100028 + 8 * j)).getD 0 0 =
        wordAt z.mem 0x80100028 := by simp [List.getD_eq_getElem?_getD]
    rw [q]
    show (wordAt z.mem 0x80100028).toBitVec.toNat % 2 = 0
    rw [wordAt_word w0]
    have : (Sail.BitVec.update mepc 0 0#1).getLsbD 0 = false := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange']
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega

/-- while the program runs: every step is safe; a trap leads back to the kernel -/
theorem user_again [QuietHooks] [QuietMemory] [QuietDevices] {v blocks u d0} {P : Mc → Prop} (keeps_ : ∀ c, InUser u d0 c → P c)
    (after : ∀ (z : St) (x : Mc), Trapped u z → (∀ b, ¬ may u.write b → x.disk b = d0 b) →
      Until image v blocks (Good image v blocks u d0) P { x with s := z })
    (c : Mc) (h : InUser u d0 c) : Good image v blocks u d0 c ∧
      ∀ y, Step image v blocks c y →
        Until image v blocks (Good image v blocks u d0) P y := by
  obtain ⟨t, lo, hi, run, back⟩ := h.way
  have user : User c.s := run.user
  have no : ∀ d, ¬ atM c.s d := fun d at_ => by
    have := at_.2.symm.trans user
    cases this
  refine ⟨⟨h.disk, no _, fun m => absurd (m.symm.trans user) (by simp),
    fun a => absurd a (no _)⟩, fun y st => ?_⟩
  cases st with
  | cpu s2 one _ round _ keeps =>
    rw [keeps (no _)]
    by_cases still : s2.regs.get? .cur_privilege = some .User
    · exact .here _ (keeps_ _ ⟨⟨t, lo, hi, run.step one still, back⟩, h.disk⟩)
    · obtain ⟨z, up, tr, _⟩ := back c.s s2 run one still
      exact via_until up c h.disk (after z c tr h.disk)
  | init _ at_ _ => exact absurd at_ (no _)
  | io _ at_ _ => exact absurd at_ (no _)
  | put _ at_ _ => exact absurd at_ (no _)
  | time _ mtime mcycle mip cmp =>
    exact .here _ (keeps_ _ ⟨⟨t, lo, hi, run.time mtime mcycle mip cmp, back⟩, h.disk⟩)

theorem into_box [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v blocks u d0} {c : Mc}
    (top : Top u d0 c) (fit : Fits image u) {s' : St} (d : AtDown c.s s') (x : Mc)
    (disk : ∀ b, ¬ may u.write b → x.disk b = d0 b) :
    Until image v blocks (Good image v blocks u d0)
      (fun y => InUser u d0 y ∧ ∀ r, Kept r → y.s.regs.get? r = c.s.regs.get? r)
      { x with s := s' } :=
  into_box_gen closed_until top fit d x disk (fun y h r _ _ _ _ => .here y ⟨h, r⟩)

end Restricted.Kernel
