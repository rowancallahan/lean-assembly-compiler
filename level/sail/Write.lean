-- SPDX-License-Identifier: GPL-2.0-only
import Translate
/-! # The model writes real memory: 8 bytes -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {x : BitVec 64}
theorem cut (v : BitVec (8 * 8)) (k : Nat) (h : k < 8) : (to_bytes_le (n := 8) v)[k] = v.extractLsb' (8 * k) 8 := by
  simp only [to_bytes_le, forIn_eq]
  simp [round, Id.run]
  simp only [pure]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [vectorUpdate, Sail.BitVec.extractLsb] <;> rfl
theorem back_to (v : BitVec (8 * 8)) : vecbytes_to_bitvec (to_bytes_le (n := 8) v) = v := by
  have e : to_bytes_le (n := 8) v = #v[v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8] := by
    apply Vector.ext; intro k h; rw [cut v k h]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [e]; simp only [vecbytes_to_bitvec, Vector.foldl_mk, List.foldl_toArray, List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : i < 64 := hi
  simp only [BitVec.or_eq, BitVec.shiftLeft_eq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  have part (c : Nat) (hc : c < 8) : ((decide (i < 8 * 8) && !decide (i < c * 8)) && (decide (i - c * 8 < 8 * 8) && (decide (i - c * 8 < 8) && v.getLsbD (8 * c + (i - c * 8))))) = (decide (i / 8 = c) && v.getLsbD i) := by
    by_cases k : i / 8 = c
    · rw [show 8 * c + (i - c * 8) = i by omega]; simp [k, show i < 64 by omega, show ¬ i < c * 8 by omega, show i - c * 8 < 64 by omega, show i - c * 8 < 8 by omega]
    · rcases (by omega : i < c * 8 ∨ ¬ i - c * 8 < 8) with z | z <;> simp [k, z]
  have z : (BitVec.zero (8 * 8)).getLsbD i = false := by simp [BitVec.zero]
  have p0 := part 0 (by omega); have p1 := part 1 (by omega); have p2 := part 2 (by omega); have p3 := part 3 (by omega); have p4 := part 4 (by omega); have p5 := part 5 (by omega); have p6 := part 6 (by omega); have p7 := part 7 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul] at p0 p1 p2 p3 p4 p5 p6 p7 z ⊢
  rw [p0, p1, p2, p3, p4, p5, p6, p7, z]
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with k | k | k | k | k | k | k | k <;> simp [k]
theorem sail_write (n : Nat) (acc : x86_mem_acc) (a : BitVec 64) (v : Vector (BitVec 8) n) (s : St) (Q : Result (Option Bool) Unit → St → Prop) (E) :
    Runs (ArchSem.sail_mem_write (⟨acc, a, (), n, 0⟩ : Mem_request n 0 64 Unit x86_mem_acc) v #v[]) Q E s ↔ Q (.Ok none) (s.put a n (vecbytes_to_bitvec v)) := Iff.rfl
theorem write8 (acc : x86_mem_acc) (a v : BitVec 64) (s : St) (Q : Unit → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_write_acc acc a v) Q E s ↔ Q () (s.put a 8 v) := by
  simp [phys_write_acc, a20_mask, bind', h1, h2, mem_write_event]
  rw [sail_write]; simp [back_to]
theorem store8 (s : St) (h : Sit m s) (v q : BitVec 64) (g : Leads m s .PT_Write x q) (al : x.toNat % 8 = 0) (Q : Unit → St → Prop) (E) (k : ∀ c, Known m c → Q () ((s.set .ptc c).put q 8 v)) :
    Runs (write_mem_linear x v) Q E s := by
  obtain ⟨r, d, e, al', dd⟩ := g
  simp [write_mem_linear, bind', ite', note _ _ _ _ _ _ h.quiet, acc_data, h.plain.free]
  rw [ite_eq_left (single x 8 al (by decide) _)]
  refine translate .PT_Write s h.tables h.plain _ _ q r d e h.known al' dd fun c hc => ?_
  have p' := h.plain.ptc c
  rw [write8 _ _ _ _ _ _ p'.ept p'.a20]; exact k c hc
end Runs
