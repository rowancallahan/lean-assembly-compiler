/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One round of the loop. -/
import Restricted.KernelStart
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

/- The 8-byte words in the input of `decide`. -/

theorem le8_bits (v : UInt64) (i : Nat) (h : i < 8) :
    ((le8 v)[i]'(by simpa [le8] using h)).toBitVec = v.toBitVec.extractLsb' (8 * i) 8 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq; simp [le8, Nat.shiftRight_eq_div_pow])

theorem words_get (ws : List UInt64) (j i : Nat) (hj : j < ws.length) (hi : i < 8) :
    (words ws)[8 * j + i]? = some ((le8 ws[j])[i]'(by simpa [le8] using hi)) := by
  induction ws generalizing j with
  | nil => cases hj
  | cons w ws ih =>
    have e : words (w :: ws) = le8 w ++ words ws := by simp [words]
    have l : (le8 w).length = 8 := rfl
    rw [e]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by omega), show 8 * 0 + i = i by omega,
        List.getElem?_eq_getElem (by omega)]
      rfl
    | succ j =>
      rw [List.getElem?_append_right (by omega),
        show 8 * (j + 1) + i - (le8 w).length = 8 * j + i by omega]
      exact ih j (by simpa using hj)

theorem holds_word {s : St} {a : Nat} {ws : List UInt64} (h : Holds s a (words ws)) (j : Nat)
    (hj : j < ws.length) : Word s.mem (a + 8 * j) ws[j].toBitVec := by
  intro i hi
  have g := words_get ws j i hj hi
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 g
  rw [show a + 8 * j + i = a + (8 * j + i) by omega, h _ lt, e, le8_bits _ _ hi]

/-- the list of words that `encode` writes out -/
def inWords (u : Setup) (p : List UInt64) : List UInt64 :=
  [u.start, u.length, u.blocks, u.read.length.toUInt64, u.write.length.toUInt64] ++ p ++
    pairs u.read ++ pairs u.write

theorem encode_words (u : Setup) (p : List UInt64) : encode u p = words (inWords u p) := rfl

theorem inWords_reg (u : Setup) (p : List UInt64) (hp : p.length = 50) (i : Nat) (hi : i < 50) :
    (inWords u p)[5 + i]? = some (p.getD i 0) := by
  have e : inWords u p = [u.start, u.length, u.blocks, u.read.length.toUInt64,
      u.write.length.toUInt64] ++ (p ++ (pairs u.read ++ pairs u.write)) := by simp [inWords]
  rw [e, List.getElem?_append_right (by simp),
    show 5 + i - [u.start, u.length, u.blocks, u.read.length.toUInt64,
      u.write.length.toUInt64].length = i by simp, List.getElem?_append_left (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem reg_word {s : St} {u : Setup} {p : List UInt64} (hp : p.length = 50)
    (h : Holds s 0x80100000 (encode u p)) (i : Nat) (hi : i < 50) :
    Word s.mem (0x80100028 + 8 * i) (p.getD i 0).toBitVec := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (inWords_reg u p hp i hi)
  have w := holds_word (ws := inWords u p) h (5 + i) lt
  rw [e, show 0x80100000 + 8 * (5 + i) = 0x80100028 + 8 * i by omega] at w
  exact w

theorem encode_length (u : Setup) (p : List UInt64) (hp : p.length = 50) (fit : Fits image u) :
    (encode u p).length = 472 := by
  have : u.read.length + u.write.length = 2 := fit.count
  rw [encode_words, words_length]
  simp [inWords, pairs_length, hp]; omega

/-- outside the middle part the middle part does not matter -/
theorem middle {α : Type} (a b c d : List α) (i : Nat) (same : b.length = d.length)
    (out : i < a.length ∨ a.length + b.length ≤ i) : (a ++ b ++ c)[i]? = (a ++ d ++ c)[i]? := by
  simp only [List.getElem?_append, List.length_append, ← same]
  rcases out with h | h
  · rw [if_pos (by omega), if_pos h, if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- only the bytes 16..23 of the input say how many blocks the disk has -/
theorem encode_blocks (u : Setup) (b : UInt64) (p : List UInt64) (i : Nat) (h : i < 16 ∨ 24 ≤ i) :
    (encode u p)[i]? = (encode { u with blocks := b } p)[i]? := by
  have split : ∀ v : UInt64, encode { u with blocks := v } p =
      words [u.start, u.length] ++ le8 v ++ words ([u.read.length.toUInt64,
        u.write.length.toUInt64] ++ p ++ pairs u.read ++ pairs u.write) := fun v => by
    simp [encode, words]
  have same : encode u p = encode { u with blocks := u.blocks } p := rfl
  have l1 : (words [u.start, u.length]).length = 16 := rfl
  have l2 : ∀ v, (le8 v).length = 8 := fun _ => rfl
  rw [same, split, split]
  exact middle _ _ _ _ i (by rw [l2, l2]) (by rw [l1, l2]; omega)

/-- the block count, once the start code has stored it, completes the input -/
theorem input_stored {s t : St} {u : Setup} {p : List UInt64} (hp : p.length = 50) (fit : Fits image u)
    (old : Holds s 0x80100000 (encode { u with blocks := 0 } p)) (bl : Blocks u.blocks t)
    (same : ∀ a, 0x80100000 ≤ a → a < 0x801001d8 → ¬ (0x80100010 ≤ a ∧ a < 0x80100018) →
      t.mem[a]? = s.mem[a]?) : Holds t 0x80100000 (encode u p) := by
  intro i hi
  have len := encode_length u p hp fit
  have len0 := encode_length { u with blocks := 0 } p hp ⟨fit.window, fit.count⟩
  by_cases h : 16 ≤ i ∧ i < 24
  · obtain ⟨j, rfl⟩ : ∃ j, i = 16 + j := ⟨i - 16, by omega⟩
    have hj : j < 8 := by omega
    have w := bl j hj
    rw [show 0x80100000 + (16 + j) = 0x80100010 + j by omega, w]
    have g := words_get (inWords u p) 2 j (by simp [inWords]) hj
    have two : (inWords u p)[2]'(by simp [inWords]) = u.blocks := rfl
    rw [two, ← encode_words] at g
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 g
    have e' : (encode u p)[16 + j]'hi = (le8 u.blocks)[j]'(by simpa [le8] using hj) := e
    rw [e', le8_bits _ _ hj]
    have v : BitVec.ofNat 64 u.blocks.toNat = u.blocks.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [v]
  · have o : i < 16 ∨ 24 ≤ i := by omega
    rw [same _ (by omega) (by omega) (by omega)]
    have g := encode_blocks u 0 p i o
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at g
    rw [old i (by omega), Option.some.inj g]

/-- the state at the top of the loop -/
structure Top (u : Setup) (d0 : Disk) (c : Mc) : Prop where
  own : Own c.s
  here : atM c.s image.run
  s0 : xval c.s.regs 8 = at_P
  rep : ∃ a, Rep c.s a ∧ (∀ i < 64, a.cfg[i]! = 0#8) ∧
    _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2 ∧
    a.m &&& keptMask = 0x0000000A00000000#64
  loaded : Loaded c.s
  input : ∃ p : List UInt64, p.length = 50 ∧ Holds c.s 0x80100000 (encode u p) ∧
    (p.getD 0 0).toNat % 2 = 0
  ram : Present c.s 0x80000000 0x82000000
  disk : ∀ b, ¬ may u.write b → c.disk b = d0 b

theorem code_below {p : Nat × BitVec 8} (h : p ∈ image.code) : p.1 < 0x80100000 := by
  obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 h
  have := text_small
  subst e; show 0x80000000 + k < _; omega

theorem top_of_start {u program} {x c : Mc} (b : BootFor MisaOk image u program x) (fit : Fits image u)
    (h : AtRun (noMenv x.s) c.s) (bl : Blocks u.blocks c.s) (disk : c.disk = x.disk) :
    Top u x.disk c := by
  obtain ⟨a, r, cfg, mpp⟩ := b.machine
  have keep : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → ∀ v, (noMenv x.s).regs.get? q = v → c.s.regs.get? q = v :=
    fun q c1 c2 c3 c4 c5 c6 v e => (h.frame q c1 c2 c3 c4 c5 c6).trans e
  obtain ⟨m, mh⟩ := h.own.mach
  have me : m = a.m := by
    have e := keep .mstatus (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ r.1.mach.mstatus
    rw [mh.mstatus] at e
    exact Option.some.inj e
  subst me
  obtain ⟨count, hcount⟩ := mh.minstret
  let a' : A := { a with pc := at_run, x := xval c.s.regs, mem := c.s.mem, mtvec := at_panic,
                         minstret := count }
  have k := fun q (c1 : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment ∧ q ≠ .mtvec) =>
    keep q c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2
  have rep : Rep c.s a' :=
    ⟨{ rest := fun q kq => k q ⟨kq.not_x, (kq.ne .PC (by decide)), (kq.ne .nextPC (by decide)), (kq.ne .minstret (by decide)), (kq.ne .minstret_increment (by decide)), (kq.ne .mtvec (by decide))⟩ _ (r.1.rest q kq)
       mach := mh, x := fun _ => rfl, mem := rfl
       mscratch := k _ (by decide) _ r.1.mscratch
       mtvec := h.mtvec
       medeleg := k _ (by decide) _ r.1.medeleg
       mideleg := k _ (by decide) _ r.1.mideleg
       satp := k _ (by decide) _ r.1.satp
       senvcfg := k _ (by decide) _ r.1.senvcfg
       mepc := k _ (by decide) _ r.1.mepc
       mcause := k _ (by decide) _ r.1.mcause
       mtval := k _ (by decide) _ r.1.mtval
       mtime := k _ (by decide) _ r.1.mtime
       mtimecmp := k _ (by decide) _ r.1.mtimecmp
       cfg := k _ (by decide) _ r.1.cfg
       pa := k _ (by decide) _ r.1.pa
       menvcfg := k _ (by decide) _ r.1.menvcfg
       tlb := k _ (by decide) _ r.1.tlb
       mip := k _ (by decide) _ r.1.mip
       mie := k _ (by decide) _ r.1.mie
       mcounteren := k _ (by decide) _ r.1.mcounteren
       minstret := hcount
       nextPC := h.own.npc }, h.here.1⟩
  have queue : 0x80100200 ≤ at_queue.toNat := by decide +kernel
  have loaded : Loaded c.s := fun p hp => by
    have := code_below hp
    rw [h.mem p.1 (by omega) (by omega)]
    exact b.code p hp
  have input : Holds c.s 0x80100000 (encode u regs0) := by
    refine input_stored (by simp [regs0]) fit b.input bl fun a lo hi out => ?_
    have : 0x80101420 = at_queue.toNat := by decide +kernel
    exact h.mem a (by omega) out
  refine ⟨h.own, h.here, h.p, ⟨a', rep, cfg, mpp⟩, loaded,
    ⟨regs0, by simp [regs0], input, by decide⟩, h.ram, fun _ _ => by rw [disk]⟩

/-- the state at the first instruction of box.S -/
structure AtDown (s s' : St) : Prop where
  own : Own s'
  here : atM s' at_decideEnd
  ra : xval s'.regs 1 = ip 27
  a0 : xval s'.regs 10 = at_P
  a1 : xval s'.regs 11 = 0x80400000#64
  a2 : xval s'.regs 12 = 0x80410000#64
  /-- the slice -/
  a3 : xval s'.regs 13 = 10000000#64
  s0 : xval s'.regs 8 = at_P
  mem : s'.mem = s.mem
  /-- the history that `predown` takes away; the counter is zeroed, then three instructions -/
  minstret : s'.regs.get? .minstret = some 3#64
  mcause : s'.regs.get? .mcause = some 0#64
  mtval : s'.regs.get? .mtval = some 0#64
  frame : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    r ≠ .mcause → r ≠ .mtval → s'.regs.get? r = s.regs.get? r

/-- the first instruction of a round: the counter goes up -/
theorem adv_run {v blocks} {u : Setup} {d0 : Disk} {G : Mc → Prop} {x : Mc} {t : St} {b : Bool} (own : Own x.s)
    (here : x.s.regs.get? .PC = some image.run) (st : try_step 0 false x.s = .ok b t)
    (disk : ∀ n, ¬ may u.write n → x.disk n = d0 n)
    (k : G { x with s := t, round := x.round + 1 }) :
    (∃ y, Step image v blocks x y) ∧ ∀ y, Step image v blocks x y → G y := by
  have at_ : atM x.s image.run := by
    obtain ⟨m, h⟩ := own.mach; exact ⟨here, h.priv⟩
  have no : ∀ d, image.run ≠ d → ¬ atM x.s d := fun d n h =>
    n (Option.some.inj (here.symm.trans h.1))
  have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM x.s d := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact no _ (by decide +kernel)
  refine ⟨⟨_, Step.cpu x t ⟨0, false, b, st⟩ nd (x.round + 1) (fun _ => rfl)
    (fun h => absurd at_ h)⟩, fun y h => ?_⟩
  obtain ⟨round, e, counts, _⟩ := only_next own st nd h
  rw [counts at_] at e
  subst e
  exact k

set_option maxHeartbeats 2000000 in
/-- from the top of the loop into box.S: fifteen instructions, four of them in `predown` -/
theorem to_down_gen {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {c : Mc}
    (t : Top u d0 c) (next_ : ∀ s', AtDown c.s s' → G { c with s := s', round := c.round + 1 }) :
    (∃ y, Step image v blocks c y) ∧ ∀ y, Step image v blocks c y → G y := by
  have h0 : c.s.regs.get? .PC = some (ip 16) := t.here.1
  have l0 : Loaded c.s := t.loaded
  have k0 : ∀ b, ¬ may u.write b → c.disk b = d0 b := t.disk
  obtain ⟨s1, st1, a1⟩ := step_mem t.own
    (atk t.own l0 16 h0 0x0000100f#32 (by decide +kernel) _ dec_0000100f rfl (by decide))
    c.s.mem (fun u m h e => by
      have same : { u with mem := c.s.mem } = u := by rw [e]; rfl
      rw [same]; exact exec_fencei h 0#12 0#5 0#5)
  refine adv_run t.own h0 st1 k0 ?_
  have h1 : s1.regs.get? .PC = some (ip 17) := a1.pc.trans (by rw [pc_plus 16 (by decide)])
  have l1 : Loaded s1 := fun p hp => by rw [a1.mem]; exact l0 p hp
  have k1 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k0
  obtain ⟨s2, st2, a2⟩ := step_reg a1.own
    (atk a1.own l1 17 h1 0x00040513#32 (by decide +kernel) _ dec_00040513 rfl (by decide))
    10 at_P (fun u m h e => by
      have w : xval u.regs (8#5 : BitVec 5).toFin + sign_extend (m := 64) (0#12) = at_P := by
        show xval u.regs 8 + _ = _
        rw [e, next_x, a1.x 8, t.s0]; decide +kernel
      have := exec_addi h 0#12 8#5 10#5
      rw [w] at this; exact this)
  refine adv hG a1.own h1 st2 (by decide +kernel) (k1) ?_
  have h2 : s2.regs.get? .PC = some (ip 18) := a2.pc.trans (by rw [pc_plus 17 (by decide)])
  have l2 : Loaded s2 := fun p hp => by rw [a2.mem]; exact l1 p hp
  have k2 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k1
  have x2 : xval s2.regs 10 = at_P := (a2.x 10).trans (set_same _ _ _ (by decide))
  obtain ⟨s3, st3, a3⟩ := step_reg a2.own
    (atk a2.own l2 18 h2 0x2010059b#32 (by decide +kernel) _ dec_2010059b rfl (by decide))
    11 513#64 (fun u m h e => by
      have w : sign_extend (m := 64) ((xval u.regs (0#5 : BitVec 5).toFin +
          sign_extend (m := 64) (513#12)).truncate 32) = 513#64 := by
        show sign_extend (m := 64) ((0#64 + sign_extend (m := 64) (513#12)).truncate 32) = _
        decide +kernel
      have := exec_addiw h 513#12 0#5 11#5
      rw [w] at this; exact this)
  refine adv hG a2.own h2 st3 (by decide +kernel) (k2) ?_
  have h3 : s3.regs.get? .PC = some (ip 19) := a3.pc.trans (by rw [pc_plus 18 (by decide)])
  have l3 : Loaded s3 := fun p hp => by rw [a3.mem]; exact l2 p hp
  have k3 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k2
  have x3 : xval s3.regs 11 = 513#64 := (a3.x 11).trans (set_same _ _ _ (by decide))
  have x3_10 : xval s3.regs 10 = at_P := (a3.x 10).trans ((set_other _ _ _ _ (by decide)).trans x2)
  obtain ⟨s4, st4, a4⟩ := step_reg a3.own
    (atk a3.own l3 19 h3 0x01659593#32 (by decide +kernel) _ dec_01659593 rfl (by decide))
    11 0x80400000#64 (fun u m h e => by
      have w : xval u.regs (11#5 : BitVec 5).toFin <<< (22#6 : BitVec 6).toNat = 0x80400000#64 := by
        show xval u.regs 11 <<< _ = _
        rw [e, next_x, x3]; decide +kernel
      have := exec_slli h 22#6 11#5 11#5
      rw [w] at this; exact this)
  refine adv hG a3.own h3 st4 (by decide +kernel) (k3) ?_
  have h4 : s4.regs.get? .PC = some (ip 20) := a4.pc.trans (by rw [pc_plus 19 (by decide)])
  have l4 : Loaded s4 := fun p hp => by rw [a4.mem]; exact l3 p hp
  have k4 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k3
  have x4 : xval s4.regs 11 = 0x80400000#64 := (a4.x 11).trans (set_same _ _ _ (by decide))
  have x4_10 : xval s4.regs 10 = at_P := (a4.x 10).trans ((set_other _ _ _ _ (by decide)).trans x3_10)
  obtain ⟨s5, st5, a5⟩ := step_reg a4.own
    (atk a4.own l4 20 h4 0x00008637#32 (by decide +kernel) _ dec_00008637 rfl (by decide))
    12 0x8000#64 (fun u m h e => by
      have w : sign_extend (m := 64) ((8#20 : BitVec 20) ++ (0#12 : BitVec 12)) = 0x8000#64 := by
        decide +kernel
      have := exec_lui h 8#20 12#5
      rw [w] at this; exact this)
  refine adv hG a4.own h4 st5 (by decide +kernel) (k4) ?_
  have h5 : s5.regs.get? .PC = some (ip 21) := a5.pc.trans (by rw [pc_plus 20 (by decide)])
  have l5 : Loaded s5 := fun p hp => by rw [a5.mem]; exact l4 p hp
  have k5 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k4
  have x5 : xval s5.regs 12 = 0x8000#64 := (a5.x 12).trans (set_same _ _ _ (by decide))
  have x5_10 : xval s5.regs 10 = at_P := (a5.x 10).trans ((set_other _ _ _ _ (by decide)).trans x4_10)
  have x5_11 : xval s5.regs 11 = 0x80400000#64 := (a5.x 11).trans ((set_other _ _ _ _ (by decide)).trans x4)
  obtain ⟨s6, st6, a6⟩ := step_reg a5.own
    (atk a5.own l5 21 h5 0x0416061b#32 (by decide +kernel) _ dec_0416061b rfl (by decide))
    12 0x8041#64 (fun u m h e => by
      have w : sign_extend (m := 64) ((xval u.regs (12#5 : BitVec 5).toFin +
          sign_extend (m := 64) (65#12)).truncate 32) = 0x8041#64 := by
        show sign_extend (m := 64) ((xval u.regs 12 + _).truncate 32) = _
        rw [e, next_x, x5]; decide +kernel
      have := exec_addiw h 65#12 12#5 12#5
      rw [w] at this; exact this)
  refine adv hG a5.own h5 st6 (by decide +kernel) (k5) ?_
  have h6 : s6.regs.get? .PC = some (ip 22) := a6.pc.trans (by rw [pc_plus 21 (by decide)])
  have l6 : Loaded s6 := fun p hp => by rw [a6.mem]; exact l5 p hp
  have k6 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k5
  have x6 : xval s6.regs 12 = 0x8041#64 := (a6.x 12).trans (set_same _ _ _ (by decide))
  have x6_10 : xval s6.regs 10 = at_P := (a6.x 10).trans ((set_other _ _ _ _ (by decide)).trans x5_10)
  have x6_11 : xval s6.regs 11 = 0x80400000#64 := (a6.x 11).trans ((set_other _ _ _ _ (by decide)).trans x5_11)
  obtain ⟨s7, st7, a7⟩ := step_reg a6.own
    (atk a6.own l6 22 h6 0x01061613#32 (by decide +kernel) _ dec_01061613 rfl (by decide))
    12 0x80410000#64 (fun u m h e => by
      have w : xval u.regs (12#5 : BitVec 5).toFin <<< (16#6 : BitVec 6).toNat = 0x80410000#64 := by
        show xval u.regs 12 <<< _ = _
        rw [e, next_x, x6]; decide +kernel
      have := exec_slli h 16#6 12#5 12#5
      rw [w] at this; exact this)
  refine adv hG a6.own h6 st7 (by decide +kernel) (k6) ?_
  have h7 : s7.regs.get? .PC = some (ip 23) := a7.pc.trans (by rw [pc_plus 22 (by decide)])
  have l7 : Loaded s7 := fun p hp => by rw [a7.mem]; exact l6 p hp
  have k7 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k6
  have x7 : xval s7.regs 12 = 0x80410000#64 := (a7.x 12).trans (set_same _ _ _ (by decide))
  have x7_10 : xval s7.regs 10 = at_P := (a7.x 10).trans ((set_other _ _ _ _ (by decide)).trans x6_10)
  have x7_11 : xval s7.regs 11 = 0x80400000#64 := (a7.x 11).trans ((set_other _ _ _ _ (by decide)).trans x6_11)
  obtain ⟨s8, st8, a8⟩ := step_reg a7.own
    (atk a7.own l7 23 h7 0x009896b7#32 (by decide +kernel) _ dec_009896b7 rfl (by decide))
    13 0x989000#64 (fun u m h e => by
      have w : sign_extend (m := 64) ((2441#20 : BitVec 20) ++ (0#12 : BitVec 12)) = 0x989000#64 := by
        decide +kernel
      have := exec_lui h 2441#20 13#5
      rw [w] at this; exact this)
  refine adv hG a7.own h7 st8 (by decide +kernel) (k7) ?_
  have h8 : s8.regs.get? .PC = some (ip 24) := a8.pc.trans (by rw [pc_plus 23 (by decide)])
  have l8 : Loaded s8 := fun p hp => by rw [a8.mem]; exact l7 p hp
  have k8 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k7
  have x8 : xval s8.regs 13 = 0x989000#64 := (a8.x 13).trans (set_same _ _ _ (by decide))
  have x8_10 : xval s8.regs 10 = at_P := (a8.x 10).trans ((set_other _ _ _ _ (by decide)).trans x7_10)
  have x8_11 : xval s8.regs 11 = 0x80400000#64 := (a8.x 11).trans ((set_other _ _ _ _ (by decide)).trans x7_11)
  have x8_12 : xval s8.regs 12 = 0x80410000#64 := (a8.x 12).trans ((set_other _ _ _ _ (by decide)).trans x7)
  obtain ⟨s9, st9, a9⟩ := step_reg a8.own
    (atk a8.own l8 24 h8 0x6806869b#32 (by decide +kernel) _ dec_6806869b rfl (by decide))
    13 10000000#64 (fun u m h e => by
      have w : sign_extend (m := 64) ((xval u.regs (13#5 : BitVec 5).toFin +
          sign_extend (m := 64) (1664#12)).truncate 32) = 10000000#64 := by
        show sign_extend (m := 64) ((xval u.regs 13 + _).truncate 32) = _
        rw [e, next_x, x8]; decide +kernel
      have := exec_addiw h 1664#12 13#5 13#5
      rw [w] at this; exact this)
  refine adv hG a8.own h8 st9 (by decide +kernel) (k8) ?_
  have h9 : s9.regs.get? .PC = some (ip 25) := a9.pc.trans (by rw [pc_plus 24 (by decide)])
  have l9 : Loaded s9 := fun p hp => by rw [a9.mem]; exact l8 p hp
  have k9 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k8
  have x9 : xval s9.regs 13 = 10000000#64 := (a9.x 13).trans (set_same _ _ _ (by decide))
  have x9_10 : xval s9.regs 10 = at_P := (a9.x 10).trans ((set_other _ _ _ _ (by decide)).trans x8_10)
  have x9_11 : xval s9.regs 11 = 0x80400000#64 := (a9.x 11).trans ((set_other _ _ _ _ (by decide)).trans x8_11)
  have x9_12 : xval s9.regs 12 = 0x80410000#64 := (a9.x 12).trans ((set_other _ _ _ _ (by decide)).trans x8_12)
  obtain ⟨s10, st10, a10⟩ := step_reg a9.own
    (atk a9.own l9 25 h9 0x00002097#32 (by decide +kernel) _ dec_00002097 rfl (by decide))
    1 0x80002064#64 (fun u m h e => by
      have hpc : u.regs.get? .PC = some (ip 25) := by rw [e, next_pc]; exact h9
      have w : ip 25 + sign_extend (m := 64) ((2#20 : BitVec 20) ++ (0#12 : BitVec 12)) =
          0x80002064#64 := by decide +kernel
      have := exec_auipc h 2#20 1#5 (ip 25) hpc
      rw [w] at this; exact this)
  refine adv hG a9.own h9 st10 (by decide +kernel) (k9) ?_
  have h10 : s10.regs.get? .PC = some (ip 26) := a10.pc.trans (by rw [pc_plus 25 (by decide)])
  have l10 : Loaded s10 := fun p hp => by rw [a10.mem]; exact l9 p hp
  have k10 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k9
  have x10 : xval s10.regs 1 = 0x80002064#64 := (a10.x 1).trans (set_same _ _ _ (by decide))
  have x10_10 : xval s10.regs 10 = at_P := (a10.x 10).trans ((set_other _ _ _ _ (by decide)).trans x9_10)
  have x10_11 : xval s10.regs 11 = 0x80400000#64 := (a10.x 11).trans ((set_other _ _ _ _ (by decide)).trans x9_11)
  have x10_12 : xval s10.regs 12 = 0x80410000#64 := (a10.x 12).trans ((set_other _ _ _ _ (by decide)).trans x9_12)
  have x10_13 : xval s10.regs 13 = 10000000#64 := (a10.x 13).trans ((set_other _ _ _ _ (by decide)).trans x9)
  obtain ⟨s11, st11, a11⟩ := step_jump a10.own
    (atk a10.own l10 26 h10 0x948080e7#32 (by decide +kernel) _ dec_948080e7 rfl (by decide))
    (ip 1643) 1 (ip 27) (fun u m h e => by
      have v : xval u.regs (1#5 : BitVec 5).toFin + sign_extend (m := 64) (2376#12) =
          ip 1643 := by
        show xval u.regs 1 + _ = _
        rw [e, next_x, x10]; decide +kernel
      have np : u.regs.get? .nextPC = some (ip 27) := by rw [e, next_npc, pc_plus 26 (by decide)]
      exact exec_jalr_link h 2376#12 1#5 1#5 (ip 1643) (ip 27) v (by decide +kernel) np)
    (rdy_jalr 2376#12 1#5 1#5 (by rw [show xval s10.regs (1#5 : BitVec 5).toFin = _ from x10]; try decide +kernel)
    (by decide +kernel))
  refine adv hG a10.own h10 st11 (by decide +kernel) (k10) ?_
  have frame : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
      s11.regs.get? r = c.s.regs.get? r := fun q c1 c2 c3 c4 c5 =>
    (a11.frame q c1 c2 c3 c4 c5 c2).trans ((a10.frame q c1 c2 c3 c4 c5 c2).trans ((a9.frame q c1 c2 c3 c4 c5 c2).trans ((a8.frame q c1 c2 c3 c4 c5 c2).trans ((a7.frame q c1 c2 c3 c4 c5 c2).trans ((a6.frame q c1 c2 c3 c4 c5 c2).trans ((a5.frame q c1 c2 c3 c4 c5 c2).trans ((a4.frame q c1 c2 c3 c4 c5 c2).trans ((a3.frame q c1 c2 c3 c4 c5 c2).trans ((a2.frame q c1 c2 c3 c4 c5 c2).trans (a1.frame q c1 c2 c3 c4 c5 c2))))))))))
  have mem : s11.mem = c.s.mem := by
    rw [a11.mem, a10.mem, a9.mem, a8.mem, a7.mem, a6.mem, a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]
  /- predown: the history goes -/
  have h11 : s11.regs.get? .PC = some (ip 1643) := a11.pc
  have l11 : Loaded s11 := fun p hp => by rw [a11.mem]; exact l10 p hp
  have k11 : ∀ b, ¬ may u.write b → c.disk b = d0 b := k10
  obtain ⟨s12, st12, a12, m12⟩ := step_minstret a11.own
    (atk a11.own l11 1643 h11 0xb0201073#32 (by decide +kernel) _ dec_b0201073 rfl (by decide))
  refine adv hG a11.own h11 st12 (by decide +kernel) k11 ?_
  have h12 : s12.regs.get? .PC = some (ip 1644) := a12.pc.trans (by rw [pc_plus 1643 (by decide)])
  have l12 : Loaded s12 := fun p hp => by rw [a12.mem]; exact l11 p hp
  obtain ⟨s13, st13, a13, cause, m13⟩ := step_csr a12.own
    (atk a12.own l12 1644 h12 0x34201073#32 (by decide +kernel) _ dec_34201073 rfl (by decide))
    .mcause 0#64 (.inl rfl) (fun _ _ h => exec_csrw_mcause h)
  refine adv hG a12.own h12 st13 (by decide +kernel) k11 ?_
  have h13 : s13.regs.get? .PC = some (ip 1645) := a13.pc.trans (by rw [pc_plus 1644 (by decide)])
  have l13 : Loaded s13 := fun p hp => by rw [a13.mem]; exact l12 p hp
  obtain ⟨s14, st14, a14, val, m14⟩ := step_csr a13.own
    (atk a13.own l13 1645 h13 0x34301073#32 (by decide +kernel) _ dec_34301073 rfl (by decide))
    .mtval 0#64 (.inr rfl) (fun _ _ h => exec_csrw_mtval h)
  refine adv hG a13.own h13 st14 (by decide +kernel) k11 ?_
  have h14 : s14.regs.get? .PC = some (ip 1646) := a14.pc.trans (by rw [pc_plus 1645 (by decide)])
  have l14 : Loaded s14 := fun p hp => by rw [a14.mem]; exact l13 p hp
  obtain ⟨s15, st15, a15, m15⟩ := step_jump_count a14.own
    (atk a14.own l14 1646 h14 0xbc9ff06f#32 (by decide +kernel) _ dec_bc9ff06f rfl (by decide))
    at_decideEnd 0 (ip 1647) (fun uu m h e => by
      have hpc : uu.regs.get? .PC = some (ip 1646) := by rw [e, next_pc]; exact h14
      have np : uu.regs.get? .nextPC = some (ip 1647) := by
        rw [e, next_npc, pc_plus 1646 (by decide)]
      have t : ip 1646 + sign_extend (m := 64) (2096072#21) = at_decideEnd := by decide +kernel
      have := exec_jal h 2096072#21 0#5 (ip 1646) (ip 1647) hpc np (by rw [t]; decide +kernel)
      rwa [t] at this)
    (rdy_jal 2096072#21 0#5 h14 (by decide +kernel))
  refine adv hG a14.own h14 st15 (by decide +kernel) k11 ?_
  have x15 : ∀ j, xval s15.regs j = xval s11.regs j := fun j => by
    have e : Kernel.set (xval s14.regs) 0 (ip 1647) j = xval s14.regs j := by
      unfold Kernel.set; rw [if_neg (by rintro ⟨a, b⟩; exact b a)]
    rw [a15.x j, e, a14.x j, a13.x j, a12.x j]
  have frame15 : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
      r ≠ .minstret_increment → r ≠ .mcause → r ≠ .mtval →
      s15.regs.get? r = c.s.regs.get? r := fun q c1 c2 c3 c4 c5 c6 c7 =>
    (a15.frame q c1 c2 c3 c4 c5 c2).trans ((a14.frame q c1 c2 c3 c4 c5 c7).trans
      ((a13.frame q c1 c2 c3 c4 c5 c6).trans ((a12.frame q c1 c2 c3 c4 c5 c2).trans
        (frame q c1 c2 c3 c4 c5))))
  have cause15 : s15.regs.get? .mcause = some 0#64 :=
    (a15.frame .mcause (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((a14.frame .mcause (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans cause)
  have val15 : s15.regs.get? .mtval = some 0#64 :=
    (a15.frame .mtval (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans val
  have mem15 : s15.mem = c.s.mem := by rw [a15.mem, a14.mem, a13.mem, a12.mem]; exact mem
  refine next_ s15 { own := a15.own, here := ?_, ra := ?_, a0 := ?_, a1 := ?_, a2 := ?_, a3 := ?_, s0 := ?_,
                     minstret := m15 _ (m14 _ (m13 _ m12)),
                     mem := mem15, mcause := cause15, mtval := val15, frame := frame15 }
  · obtain ⟨m, h⟩ := a15.own.mach; exact ⟨a15.pc, h.priv⟩
  · exact (x15 1).trans ((a11.x 1).trans (set_same _ _ _ (by decide)))
  · exact (x15 10).trans ((a11.x 10).trans ((set_other _ _ _ _ (by decide)).trans x10_10))
  · exact (x15 11).trans ((a11.x 11).trans ((set_other _ _ _ _ (by decide)).trans x10_11))
  · exact (x15 12).trans ((a11.x 12).trans ((set_other _ _ _ _ (by decide)).trans x10_12))
  · exact (x15 13).trans ((a11.x 13).trans ((set_other _ _ _ _ (by decide)).trans x10_13))
  · refine (x15 8).trans ((a11.x 8).trans ((set_other _ _ _ _ (by decide)).trans ?_))
    rw [a10.x 8, set_other _ _ _ _ (by decide), a9.x 8, set_other _ _ _ _ (by decide),
      a8.x 8, set_other _ _ _ _ (by decide), a7.x 8, set_other _ _ _ _ (by decide),
      a6.x 8, set_other _ _ _ _ (by decide), a5.x 8, set_other _ _ _ _ (by decide),
      a4.x 8, set_other _ _ _ _ (by decide), a3.x 8, set_other _ _ _ _ (by decide),
      a2.x 8, set_other _ _ _ _ (by decide), a1.x 8]
    exact t.s0

theorem to_down {v blocks u d0} {P : Mc → Prop} {c : Mc} (t : Top u d0 c)
    (next_ : ∀ s', AtDown c.s s' → Until image v blocks (Good image v blocks u d0) P
      { c with s := s', round := c.round + 1 }) :
    Until image v blocks (Good image v blocks u d0) P c := by
  have h := to_down_gen closed_until t next_
  have at_ : c.s.regs.get? .PC = some image.run := t.here.1
  exact .step c ⟨t.disk, fun p => absurd (Option.some.inj (at_.symm.trans p.1))
    (by decide +kernel), fun _ => h.1, not_back at_ (by decide +kernel)⟩
    (here_own t.own at_ (by decide +kernel) (fun _ => known_at t.own
      (atk t.own t.loaded 16 t.here.1 0x0000100f#32 (by decide +kernel) _ dec_0000100f rfl
        (by decide)) (by kready))) h.2

end Restricted.Kernel
