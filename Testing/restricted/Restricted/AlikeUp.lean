/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- ALIKE_PLAN.md, lemma 5: if two programs stop in states that agree, the way back leaves the
kernel the same registers of the program, the same window and the same cause. -/
import Restricted.KernelTwo
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box
open Proven (xval)

/-- the 50 saved words, as they are in memory -/
def savedAt (m : Bytes) : List UInt64 := (List.range 50).map fun j => wordAt m (0x80100028 + 8 * j)

/-- `z`, `z'` are what box.S's way back leaves after the program stopped at `w`, `w'`: memory is the
program's with the saved words written at `P`, and `a0` is the cause. `box_trip_via` gives both. -/
theorem up_alike (w w' : St) (m m' : Bytes) (x10 x10' : BitVec 64)
    (seen : Agree 0x80400000 0x80410000 w w') (cause mepc mtval : BitVec 64)
    (c : w.regs.get? .mcause = some cause) (e : w.regs.get? .mepc = some mepc)
    (t : w.regs.get? .mtval = some mtval) (cause' mepc' mtval' : BitVec 64)
    (c' : w'.regs.get? .mcause = some cause') (e' : w'.regs.get? .mepc = some mepc')
    (t' : w'.regs.get? .mtval = some mtval')
    (mem : m = saveProg w.mem at_P (xval w.regs) mepc cause mtval)
    (mem' : m' = saveProg w'.mem at_P (xval w'.regs) mepc' cause' mtval')
    (a0 : x10 = cause) (a0' : x10' = cause') :
    x10 = x10' ∧ (savedAt m).take 32 = (savedAt m').take 32 ∧
      ∀ i, 0x80400000 ≤ i → i < 0x80410000 → m[i]? = m'[i]? := by
  have regs := seen.regs
  have cc : cause = cause' := Option.some.inj (c.symm.trans ((regs ▸ c' : _)))
  have ee : mepc = mepc' := Option.some.inj (e.symm.trans ((regs ▸ e' : _)))
  have tt : mtval = mtval' := Option.some.inj (t.symm.trans ((regs ▸ t' : _)))
  have xx : xval w.regs = xval w'.regs := by rw [regs]
  subst cc ee tt
  rw [← xx] at mem'
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have top : at_P.toNat + 400 ≤ 0x100000000 := by rw [P]; decide
  have at_ : ∀ j < 50, (at_P + BitVec.ofNat 64 (8 * j)).toNat = 0x80100028 + 8 * j := fun j hj => by
    rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
  have word : ∀ (mm : Bytes) (j : Nat), j < 32 →
      wordAt (saveProg mm at_P (xval w.regs) mepc cause mtval) (0x80100028 + 8 * j) =
        UInt64.ofBitVec (if j = 0 then Sail.BitVec.update mepc 0 0#1
          else if h : j < 32 then xval w.regs ⟨j, h⟩ else 0) := by
    intro mm j hj
    have item : (8 * j, if j = 0 then Sail.BitVec.update mepc 0 0#1
        else if h : j < 32 then xval w.regs ⟨j, h⟩ else 0) ∈
        progWords (xval w.regs) mepc cause mtval := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
        j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨
        j = 30 ∨ j = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp [progWords] <;> rfl
    have h := prog_word mm at_P (xval w.regs) mepc cause mtval top (8 * j) _ item
    rw [at_ j (by omega)] at h
    exact UInt64.toBitVec_inj.1 (wordAt_word h)
  refine ⟨a0.trans a0'.symm, ?_, fun i lo hi => ?_⟩
  · refine List.ext_getElem (by simp [savedAt]) fun j h1 h2 => ?_
    have j32 : j < 32 := by simp [savedAt] at h1; omega
    simp only [savedAt, List.getElem_take, List.getElem_map, List.getElem_range]
    rw [mem, mem', word _ j j32, word _ j j32]
  · have far : ∀ (mm : Bytes) (n : Nat) (v : BitVec 64), n + 8 ≤ 400 →
        (put8 mm (at_P + BitVec.ofNat 64 n).toNat v)[i]? = mm[i]? := fun mm n v hn => by
      have q : (at_P + BitVec.ofNat 64 n).toNat = 0x80100028 + n := by
        rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
      rw [get_put8, if_neg (by omega)]
    rw [mem, mem']
    unfold saveProg
    simp (discharger := decide) only [far]
    exact seen.mem i lo hi

end Restricted.Kernel
