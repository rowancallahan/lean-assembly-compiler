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

theorem encode_length (u : Setup) (p : List UInt64) (hp : p.length = 50) (fit : Fits u) :
    (encode u p).length = 472 := by
  have := fit.two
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
theorem input_stored {s t : St} {u : Setup} {p : List UInt64} (hp : p.length = 50) (fit : Fits u)
    (old : Holds s 0x80100000 (encode { u with blocks := 0 } p)) (bl : Blocks u.blocks t)
    (same : ∀ a, 0x80100000 ≤ a → a < 0x801001d8 → ¬ (0x80100010 ≤ a ∧ a < 0x80100018) →
      t.mem[a]? = s.mem[a]?) : Holds t 0x80100000 (encode u p) := by
  intro i hi
  have len := encode_length u p hp fit
  have len0 := encode_length { u with blocks := 0 } p hp ⟨fit.window, fit.two⟩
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
    _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2
  loaded : Loaded c.s
  input : ∃ p : List UInt64, p.length = 50 ∧ Holds c.s 0x80100000 (encode u p) ∧
    (p.getD 0 0).toNat % 2 = 0
  ram : Present c.s 0x80000000 0x82000000
  disk : ∀ b, ¬ may u.write b → c.disk b = d0 b

theorem code_below {p : Nat × BitVec 8} (h : p ∈ image.code) : p.1 < 0x80100000 := by
  obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 h
  have := text_small
  subst e; show 0x80000000 + k < _; omega

theorem top_of_start {u program} {x c : Mc} (b : Boot image u program x) (fit : Fits u)
    (h : AtRun x.s c.s) (bl : Blocks u.blocks c.s) (disk : c.disk = x.disk) :
    Top u x.disk c := by
  obtain ⟨a, r, cfg, mpp⟩ := b.machine
  have keep : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → ∀ v, x.s.regs.get? q = v → c.s.regs.get? q = v :=
    fun q c1 c2 c3 c4 c5 c6 v e => (h.frame q c1 c2 c3 c4 c5 c6).trans e
  obtain ⟨m, mh⟩ := h.own.mach
  have me : m = a.m := by
    have e := keep .mstatus (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ r.1.mach.mstatus
    rw [mh.mstatus] at e
    exact Option.some.inj e
  subst me
  let a' : A := { a with pc := at_run, x := xval c.s.regs, mem := c.s.mem, mtvec := at_panic }
  have k := fun q (c1 : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment ∧ q ≠ .mtvec) =>
    keep q c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2
  have rep : Rep c.s a' :=
    ⟨{ mach := mh, x := fun _ => rfl, mem := rfl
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
       mcounteren := by
         obtain ⟨v, e⟩ := r.1.mcounteren
         exact ⟨v, k _ (by decide) _ e⟩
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

end Restricted.Kernel
