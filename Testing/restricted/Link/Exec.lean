/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The instructions of nano's code that the kernel does not have, and small facts about bits. -/
import Restricted.KernelOps
import Nano.Base.Riscv.Steps.GenMul

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted
open Proven (xval xset)

def shiftOfsll (a b : BitVec 64) : BitVec 64 := a <<< (b.toNat % 64)
def shiftOfsrl (a b : BitVec 64) : BitVec 64 := a >>> (b.toNat % 64)

theorem exec_srli {u : St} {m} (h : Mach u m) (k : BitVec 6) (r1 rd : BitVec 5) :
    execute (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SRLI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin >>> k.toNat) } := by
  have hx := h.xs
  have e : Sail.BitVec.extractLsb k ((Functions.log2_xlen : Int) - 1).toNat 0 = k := by
    show BitVec.extractLsb 5 0 k = k
    exact BitVec.extractLsb'_eq_self
  unfold reg; op_eval
  all_goals simp only [shift_bits_right, e, BitVec.ushiftRight_eq']
  all_goals rfl

theorem exec_mul {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_M (.MUL (reg r2, reg r1, reg rd, ⟨.Low, .Signed, .Signed⟩))) u =
      .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin * xval u.regs r2.toFin) } := by
  have hx := h.xs
  have hmul := @Proven.G.wX_bits_mul
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals rfl

theorem exec_sll {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SLL))) u = .ok (.Retire_Success ())
      { u with regs := Proven.xset u.regs rd.toFin (shiftOfsll (xval u.regs r1.toFin) (xval u.regs r2.toFin)) } := by
  have hx := h.xs
  unfold reg; op_eval
  all_goals trace_state

theorem exec_srl {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SRL))) u = .ok (.Retire_Success ())
      { u with regs := Proven.xset u.regs rd.toFin (shiftOfsrl (xval u.regs r1.toFin) (xval u.regs r2.toFin)) } := by
  have hx := h.xs
  unfold reg; op_eval
  all_goals trace_state

theorem aligned_add (pc o : BitVec 64) (a : pc.toNat % 4 = 0) (b : o.toNat % 4 = 0) :
    (pc + o).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

theorem sext_mod4 {n : Nat} (b : BitVec n) (h : 2 ≤ n ∧ n ≤ 64) :
    (b.signExtend 64).toNat % 4 = b.toNat % 4 := by
  have p : (2 : Nat) ^ 64 - 2 ^ n = 4 * (2 ^ 62 - 2 ^ (n - 2)) := by
    have e : (2 : Nat) ^ n = 4 * 2 ^ (n - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
    omega
  have lt : b.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h.2)
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt, p]
  split <;> omega

theorem drop_zero {n : Nat} (w : BitVec (n + 1)) (h : w.getLsbD 0 = false) :
    (w.extractLsb' 1 n ++ 0#1 : BitVec (n + 1)) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  cases i with
  | zero => rw [if_pos (by decide), show (0#1).getLsbD 0 = false from rfl, h]
  | succ i =>
    have c : ¬ i + 1 < 1 := by omega
    have e : i + 1 - 1 = i := by omega
    have l : i < n := by omega
    rw [if_neg c, e, BitVec.getLsbD_extractLsb', Nat.add_comm 1 i, decide_eq_true l, Bool.true_and]

/-- the bytes of eight bytes put together -/
theorem cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let x := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    x.extractLsb' 0 8 = b0 ∧ x.extractLsb' 8 8 = b1 ∧ x.extractLsb' 16 8 = b2 ∧
    x.extractLsb' 24 8 = b3 ∧ x.extractLsb' 32 8 = b4 ∧ x.extractLsb' 40 8 = b5 ∧
    x.extractLsb' 48 8 = b6 ∧ x.extractLsb' 56 8 = b7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (discharger := omega) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]

end Link
