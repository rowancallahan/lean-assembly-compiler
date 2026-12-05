/- The integer register file as a function `Fin 32 → BitVec 64`, with insert lemmas. -/
import Spec.Riscv
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

abbrev Regs := Std.ExtDHashMap Register RegisterType

def xregs : List Register := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-- `x[i]` of a register map (`x0 = 0`; a missing register reads as `0`). -/
def xval (m : Regs) : Fin 32 → BitVec 64
  | 0 => 0
  | 1 => (m.get? .x1).getD 0
  | 2 => (m.get? .x2).getD 0
  | 3 => (m.get? .x3).getD 0
  | 4 => (m.get? .x4).getD 0
  | 5 => (m.get? .x5).getD 0
  | 6 => (m.get? .x6).getD 0
  | 7 => (m.get? .x7).getD 0
  | 8 => (m.get? .x8).getD 0
  | 9 => (m.get? .x9).getD 0
  | 10 => (m.get? .x10).getD 0
  | 11 => (m.get? .x11).getD 0
  | 12 => (m.get? .x12).getD 0
  | 13 => (m.get? .x13).getD 0
  | 14 => (m.get? .x14).getD 0
  | 15 => (m.get? .x15).getD 0
  | 16 => (m.get? .x16).getD 0
  | 17 => (m.get? .x17).getD 0
  | 18 => (m.get? .x18).getD 0
  | 19 => (m.get? .x19).getD 0
  | 20 => (m.get? .x20).getD 0
  | 21 => (m.get? .x21).getD 0
  | 22 => (m.get? .x22).getD 0
  | 23 => (m.get? .x23).getD 0
  | 24 => (m.get? .x24).getD 0
  | 25 => (m.get? .x25).getD 0
  | 26 => (m.get? .x26).getD 0
  | 27 => (m.get? .x27).getD 0
  | 28 => (m.get? .x28).getD 0
  | 29 => (m.get? .x29).getD 0
  | 30 => (m.get? .x30).getD 0
  | _ => (m.get? .x31).getD 0

/-- write `x[i]` (writes to `x0` are dropped) -/
def xset (m : Regs) : Fin 32 → BitVec 64 → Regs
  | 0, _ => m
  | 1, v => m.insert .x1 v
  | 2, v => m.insert .x2 v
  | 3, v => m.insert .x3 v
  | 4, v => m.insert .x4 v
  | 5, v => m.insert .x5 v
  | 6, v => m.insert .x6 v
  | 7, v => m.insert .x7 v
  | 8, v => m.insert .x8 v
  | 9, v => m.insert .x9 v
  | 10, v => m.insert .x10 v
  | 11, v => m.insert .x11 v
  | 12, v => m.insert .x12 v
  | 13, v => m.insert .x13 v
  | 14, v => m.insert .x14 v
  | 15, v => m.insert .x15 v
  | 16, v => m.insert .x16 v
  | 17, v => m.insert .x17 v
  | 18, v => m.insert .x18 v
  | 19, v => m.insert .x19 v
  | 20, v => m.insert .x20 v
  | 21, v => m.insert .x21 v
  | 22, v => m.insert .x22 v
  | 23, v => m.insert .x23 v
  | 24, v => m.insert .x24 v
  | 25, v => m.insert .x25 v
  | 26, v => m.insert .x26 v
  | 27, v => m.insert .x27 v
  | 28, v => m.insert .x28 v
  | 29, v => m.insert .x29 v
  | 30, v => m.insert .x30 v
  | _, v => m.insert .x31 v

def getX (s : St) (i : Fin 32) : BitVec 64 := xval s.regs i
def setX (s : St) (i : Fin 32) (v : BitVec 64) : St := { s with regs := xset s.regs i v }
@[simp] theorem getX_eq (s : St) (i : Fin 32) : getX s i = xval s.regs i := rfl

theorem xval_insert_other {m : Regs} {r : Register} {v} (hr : r ∉ xregs) (j : Fin 32) :
    xval (m.insert r v) j = xval m j := by
  simp only [xregs, List.mem_cons, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, -⟩ := hr
  match j with
  | 0 => rfl
  | 1 => simp [xval, Std.ExtDHashMap.get?_insert, h1]
  | 2 => simp [xval, Std.ExtDHashMap.get?_insert, h2]
  | 3 => simp [xval, Std.ExtDHashMap.get?_insert, h3]
  | 4 => simp [xval, Std.ExtDHashMap.get?_insert, h4]
  | 5 => simp [xval, Std.ExtDHashMap.get?_insert, h5]
  | 6 => simp [xval, Std.ExtDHashMap.get?_insert, h6]
  | 7 => simp [xval, Std.ExtDHashMap.get?_insert, h7]
  | 8 => simp [xval, Std.ExtDHashMap.get?_insert, h8]
  | 9 => simp [xval, Std.ExtDHashMap.get?_insert, h9]
  | 10 => simp [xval, Std.ExtDHashMap.get?_insert, h10]
  | 11 => simp [xval, Std.ExtDHashMap.get?_insert, h11]
  | 12 => simp [xval, Std.ExtDHashMap.get?_insert, h12]
  | 13 => simp [xval, Std.ExtDHashMap.get?_insert, h13]
  | 14 => simp [xval, Std.ExtDHashMap.get?_insert, h14]
  | 15 => simp [xval, Std.ExtDHashMap.get?_insert, h15]
  | 16 => simp [xval, Std.ExtDHashMap.get?_insert, h16]
  | 17 => simp [xval, Std.ExtDHashMap.get?_insert, h17]
  | 18 => simp [xval, Std.ExtDHashMap.get?_insert, h18]
  | 19 => simp [xval, Std.ExtDHashMap.get?_insert, h19]
  | 20 => simp [xval, Std.ExtDHashMap.get?_insert, h20]
  | 21 => simp [xval, Std.ExtDHashMap.get?_insert, h21]
  | 22 => simp [xval, Std.ExtDHashMap.get?_insert, h22]
  | 23 => simp [xval, Std.ExtDHashMap.get?_insert, h23]
  | 24 => simp [xval, Std.ExtDHashMap.get?_insert, h24]
  | 25 => simp [xval, Std.ExtDHashMap.get?_insert, h25]
  | 26 => simp [xval, Std.ExtDHashMap.get?_insert, h26]
  | 27 => simp [xval, Std.ExtDHashMap.get?_insert, h27]
  | 28 => simp [xval, Std.ExtDHashMap.get?_insert, h28]
  | 29 => simp [xval, Std.ExtDHashMap.get?_insert, h29]
  | 30 => simp [xval, Std.ExtDHashMap.get?_insert, h30]
  | ⟨k+31, _⟩ => simp [xval, Std.ExtDHashMap.get?_insert, h31]

set_option hygiene false in
/-- the proof of every `xval_insert_xk` (one `match` over the 32 indices) -/
macro "xval_insert_tac" : tactic => `(tactic| (
    match j with
    | 0 => rfl
    | 1 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 2 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 3 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 4 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 5 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 6 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 7 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 8 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 9 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 10 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 11 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 12 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 13 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 14 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 15 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 16 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 17 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 18 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 19 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 20 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 21 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 22 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 23 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 24 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 25 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 26 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 27 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 28 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 29 => simp [xval, Std.ExtDHashMap.get?_insert]
    | 30 => simp [xval, Std.ExtDHashMap.get?_insert]
    | ⟨k+31, h⟩ => obtain rfl : k = 0 := (by omega); simp [xval, Std.ExtDHashMap.get?_insert]
  ))

theorem xval_insert_x1 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x1 v) j = if j = 1 then v else xval m j := by xval_insert_tac
theorem xval_insert_x2 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x2 v) j = if j = 2 then v else xval m j := by xval_insert_tac
theorem xval_insert_x3 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x3 v) j = if j = 3 then v else xval m j := by xval_insert_tac
theorem xval_insert_x4 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x4 v) j = if j = 4 then v else xval m j := by xval_insert_tac
theorem xval_insert_x5 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x5 v) j = if j = 5 then v else xval m j := by xval_insert_tac
theorem xval_insert_x6 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x6 v) j = if j = 6 then v else xval m j := by xval_insert_tac
theorem xval_insert_x7 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x7 v) j = if j = 7 then v else xval m j := by xval_insert_tac
theorem xval_insert_x8 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x8 v) j = if j = 8 then v else xval m j := by xval_insert_tac
theorem xval_insert_x9 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x9 v) j = if j = 9 then v else xval m j := by xval_insert_tac
theorem xval_insert_x10 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x10 v) j = if j = 10 then v else xval m j := by xval_insert_tac
theorem xval_insert_x11 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x11 v) j = if j = 11 then v else xval m j := by xval_insert_tac
theorem xval_insert_x12 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x12 v) j = if j = 12 then v else xval m j := by xval_insert_tac
theorem xval_insert_x13 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x13 v) j = if j = 13 then v else xval m j := by xval_insert_tac
theorem xval_insert_x14 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x14 v) j = if j = 14 then v else xval m j := by xval_insert_tac
theorem xval_insert_x15 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x15 v) j = if j = 15 then v else xval m j := by xval_insert_tac
theorem xval_insert_x16 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x16 v) j = if j = 16 then v else xval m j := by xval_insert_tac
theorem xval_insert_x17 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x17 v) j = if j = 17 then v else xval m j := by xval_insert_tac
theorem xval_insert_x18 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x18 v) j = if j = 18 then v else xval m j := by xval_insert_tac
theorem xval_insert_x19 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x19 v) j = if j = 19 then v else xval m j := by xval_insert_tac
theorem xval_insert_x20 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x20 v) j = if j = 20 then v else xval m j := by xval_insert_tac
theorem xval_insert_x21 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x21 v) j = if j = 21 then v else xval m j := by xval_insert_tac
theorem xval_insert_x22 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x22 v) j = if j = 22 then v else xval m j := by xval_insert_tac
theorem xval_insert_x23 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x23 v) j = if j = 23 then v else xval m j := by xval_insert_tac
theorem xval_insert_x24 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x24 v) j = if j = 24 then v else xval m j := by xval_insert_tac
theorem xval_insert_x25 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x25 v) j = if j = 25 then v else xval m j := by xval_insert_tac
theorem xval_insert_x26 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x26 v) j = if j = 26 then v else xval m j := by xval_insert_tac
theorem xval_insert_x27 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x27 v) j = if j = 27 then v else xval m j := by xval_insert_tac
theorem xval_insert_x28 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x28 v) j = if j = 28 then v else xval m j := by xval_insert_tac
theorem xval_insert_x29 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x29 v) j = if j = 29 then v else xval m j := by xval_insert_tac
theorem xval_insert_x30 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x30 v) j = if j = 30 then v else xval m j := by xval_insert_tac
theorem xval_insert_x31 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x31 v) j = if j = 31 then v else xval m j := by xval_insert_tac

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
