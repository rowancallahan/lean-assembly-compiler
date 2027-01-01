-- SPDX-License-Identifier: GPL-2.0-only
import Loop
/-! # The model reads real memory: 1, 2 and 8 bytes -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
theorem ite' {α : Type} (c : Prop) [Decidable c] (a b : SailM α) (Q : α → St → Prop) (E s) : Runs (if c then a else b) Q E s ↔ if c then Runs a Q E s else Runs b Q E s := by split <;> rfl
theorem upd {w : Nat} (x : BitVec w) (hi lo : Nat) (y : BitVec (hi - lo + 1)) (i : Nat) : (Sail.BitVec.updateSubrange x hi lo y).getLsbD i = if i < w then (if lo ≤ i ∧ i < lo + (hi - lo + 1) then y.getLsbD (i - lo) else x.getLsbD i) else false := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < w
  · by_cases a : i < lo
    · have : ¬ lo ≤ i := by omega
      simp [h, a, this]
    · by_cases b : i - lo < hi - lo + 1
      · have c : lo ≤ i := by omega
        have d : i < lo + (hi - lo + 1) := by omega
        have e : i - lo < w := by omega
        simp [h, a, b, c, d, e]
      · have d : ¬ i < lo + (hi - lo + 1) := by omega
        simp [h, a, b, d, BitVec.getLsbD_of_ge y (i - lo) (by omega)]
  · simp [h, BitVec.getLsbD_of_ge x i (by omega)]
theorem part {n : Nat} (x : BitVec (8 * n)) (k : Nat) (h : k < n) : (bitvec_to_vecbytes x)[k] = x.extractLsb' (8 * k) 8 := by simp [bitvec_to_vecbytes, Sail.BitVec.slice]
theorem back8 (x : BitVec (8 * 8)) : from_bytes_le (bitvec_to_vecbytes x) = x := by
  simp only [from_bytes_le, forIn_eq]
  simp [round, Id.run]
  simp only [pure]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : i < 64 := hi
  simp only [upd]
  repeat' split
  all_goals first | omega | (simp; done) | skip
  all_goals
    refine (congrArg (fun y => BitVec.getLsbD y _) (part x _ ?h)).trans ?_
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem back2 (x : BitVec (8 * 2)) : from_bytes_le (bitvec_to_vecbytes x) = x := by
  simp only [from_bytes_le, forIn_eq]
  simp [round, Id.run]
  simp only [pure]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : i < 16 := hi
  simp only [upd]
  repeat' split
  all_goals first | omega | (simp; done) | skip
  all_goals
    refine (congrArg (fun y => BitVec.getLsbD y _) (part x _ ?h)).trans ?_
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]; congr 1; omega
@[simp] theorem assert_true (x : String) (Q : Unit → St → Prop) (E s) : Runs (sail_assert true x) Q E s ↔ Q () s := Iff.rfl
theorem sail_read (n : Nat) (acc : x86_mem_acc) (a : BitVec 64) (s : St) (Q : Result (Vector (BitVec 8) n × Vector Bool 0) Unit → St → Prop) (E) : Runs (ArchSem.sail_mem_read (⟨acc, a, (), n, 0⟩ : Mem_request n 0 64 Unit x86_mem_acc)) Q E s ↔ Q (.Ok (bitvec_to_vecbytes (s.get a n), bitvec_to_vecbool 0#0)) s := Iff.rfl
theorem read8 (acc : x86_mem_acc) (a : BitVec 64) (s : St) (Q : BitVec 64 → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_read_acc acc a) Q E s ↔ Q (s.get a 8) s := by
  simp [phys_read_acc, a20_mask, bind', h1, h2, mem_read_event]
  rw [sail_read]; simp [back8]; exact iff_of_eq (congrArg (Q · s) (BitVec.setWidth_eq (s.get a 8)))
theorem read2 (acc : x86_mem_acc) (a : BitVec 64) (s : St) (Q : BitVec 16 → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_read_acc acc a) Q E s ↔ Q (s.get a 2) s := by
  simp [phys_read_acc, a20_mask, bind', h1, h2, mem_read_event]
  rw [sail_read]; simp [back2]; exact iff_of_eq (congrArg (Q · s) (BitVec.setWidth_eq (s.get a 2)))
end Runs
