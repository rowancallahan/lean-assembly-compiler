/- The integer register file as a function `Fin 32 → BitVec 64`, with insert lemmas. -/
import Nano.Base.Riscv.Steps.RegsX1
import Nano.Base.Riscv.Steps.RegsX2
import Nano.Base.Riscv.Steps.RegsX3
import Nano.Base.Riscv.Steps.RegsX4
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

theorem xval_xset {m : Regs} {rd : Fin 32} {v} (j : Fin 32) :
    xval (xset m rd v) j = if j = rd ∧ j ≠ 0 then v else xval m j := by
  match rd with
  | 0 => simp [xset]
  | 1 => simp only [xset, xval_insert_x1]; by_cases hj : j = 1 <;> simp [hj]
  | 2 => simp only [xset, xval_insert_x2]; by_cases hj : j = 2 <;> simp [hj]
  | 3 => simp only [xset, xval_insert_x3]; by_cases hj : j = 3 <;> simp [hj]
  | 4 => simp only [xset, xval_insert_x4]; by_cases hj : j = 4 <;> simp [hj]
  | 5 => simp only [xset, xval_insert_x5]; by_cases hj : j = 5 <;> simp [hj]
  | 6 => simp only [xset, xval_insert_x6]; by_cases hj : j = 6 <;> simp [hj]
  | 7 => simp only [xset, xval_insert_x7]; by_cases hj : j = 7 <;> simp [hj]
  | 8 => simp only [xset, xval_insert_x8]; by_cases hj : j = 8 <;> simp [hj]
  | 9 => simp only [xset, xval_insert_x9]; by_cases hj : j = 9 <;> simp [hj]
  | 10 => simp only [xset, xval_insert_x10]; by_cases hj : j = 10 <;> simp [hj]
  | 11 => simp only [xset, xval_insert_x11]; by_cases hj : j = 11 <;> simp [hj]
  | 12 => simp only [xset, xval_insert_x12]; by_cases hj : j = 12 <;> simp [hj]
  | 13 => simp only [xset, xval_insert_x13]; by_cases hj : j = 13 <;> simp [hj]
  | 14 => simp only [xset, xval_insert_x14]; by_cases hj : j = 14 <;> simp [hj]
  | 15 => simp only [xset, xval_insert_x15]; by_cases hj : j = 15 <;> simp [hj]
  | 16 => simp only [xset, xval_insert_x16]; by_cases hj : j = 16 <;> simp [hj]
  | 17 => simp only [xset, xval_insert_x17]; by_cases hj : j = 17 <;> simp [hj]
  | 18 => simp only [xset, xval_insert_x18]; by_cases hj : j = 18 <;> simp [hj]
  | 19 => simp only [xset, xval_insert_x19]; by_cases hj : j = 19 <;> simp [hj]
  | 20 => simp only [xset, xval_insert_x20]; by_cases hj : j = 20 <;> simp [hj]
  | 21 => simp only [xset, xval_insert_x21]; by_cases hj : j = 21 <;> simp [hj]
  | 22 => simp only [xset, xval_insert_x22]; by_cases hj : j = 22 <;> simp [hj]
  | 23 => simp only [xset, xval_insert_x23]; by_cases hj : j = 23 <;> simp [hj]
  | 24 => simp only [xset, xval_insert_x24]; by_cases hj : j = 24 <;> simp [hj]
  | 25 => simp only [xset, xval_insert_x25]; by_cases hj : j = 25 <;> simp [hj]
  | 26 => simp only [xset, xval_insert_x26]; by_cases hj : j = 26 <;> simp [hj]
  | 27 => simp only [xset, xval_insert_x27]; by_cases hj : j = 27 <;> simp [hj]
  | 28 => simp only [xset, xval_insert_x28]; by_cases hj : j = 28 <;> simp [hj]
  | 29 => simp only [xset, xval_insert_x29]; by_cases hj : j = 29 <;> simp [hj]
  | 30 => simp only [xset, xval_insert_x30]; by_cases hj : j = 30 <;> simp [hj]
  | ⟨k+31, h⟩ => obtain rfl : k = 0 := (by omega); simp only [xset, xval_insert_x31]; by_cases hj : j = 31 <;> simp [hj]

theorem xset_get_other {m : Regs} {rd : Fin 32} {v} {r : Register} (hr : r ∉ xregs) :
    (xset m rd v).get? r = m.get? r := by
  simp only [xregs, List.mem_cons, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, -⟩ := hr
  match rd with
  | 0 => rfl
  | 1 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h1]
  | 2 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h2]
  | 3 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h3]
  | 4 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h4]
  | 5 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h5]
  | 6 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h6]
  | 7 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h7]
  | 8 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h8]
  | 9 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h9]
  | 10 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h10]
  | 11 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h11]
  | 12 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h12]
  | 13 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h13]
  | 14 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h14]
  | 15 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h15]
  | 16 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h16]
  | 17 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h17]
  | 18 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h18]
  | 19 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h19]
  | 20 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h20]
  | 21 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h21]
  | 22 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h22]
  | 23 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h23]
  | 24 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h24]
  | 25 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h25]
  | 26 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h26]
  | 27 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h27]
  | 28 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h28]
  | 29 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h29]
  | 30 => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h30]
  | ⟨k+31, _⟩ => simp [xset, Std.ExtDHashMap.get?_insert, Ne.symm h31]

theorem xset_contains {m : Regs} {rd : Fin 32} {v} {r : Register} (hr : m.contains r) :
    (xset m rd v).contains r := by
  match rd with
  | 0 => exact hr
  | 1 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 2 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 3 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 4 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 5 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 6 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 7 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 8 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 9 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 10 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 11 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 12 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 13 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 14 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 15 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 16 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 17 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 18 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 19 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 20 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 21 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 22 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 23 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 24 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 25 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 26 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 27 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 28 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 29 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | 30 => simp [xset, Std.ExtDHashMap.contains_insert, hr]
  | ⟨k+31, _⟩ => simp [xset, Std.ExtDHashMap.contains_insert, hr]

end Proven
