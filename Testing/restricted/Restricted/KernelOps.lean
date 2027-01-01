/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- What the instructions of the kernel do, that box.S does not use. -/
import Restricted.WayOps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset)

theorem exec_andi {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ANDI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin &&& sign_extend (m := 64) i) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_sub {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .SUB))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin - xval u.regs r2.toFin) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_or {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .OR))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin ||| xval u.regs r2.toFin) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_slli {u : St} {m} (h : Mach u m) (k : BitVec 6) (r1 rd : BitVec 5) :
    execute (.Make_instruction_S (.SHIFTIOP (k, reg r1, reg rd, .SLLI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin <<< k.toNat) } := by
  have hx := h.xs
  have e : Sail.BitVec.extractLsb k ((Functions.log2_xlen : Int) - 1).toNat 0 = k := by
    show BitVec.extractLsb 5 0 k = k
    exact BitVec.extractLsb'_eq_self
  unfold reg; op_eval
  all_goals simp only [shift_bits_left, e, BitVec.shiftLeft_eq']
  all_goals rfl

theorem exec_addiw {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_A (.ADDIW (i, reg r1, reg rd))) u = .ok (.Retire_Success ())
      { u with regs := (xset u.regs rd.toFin
          (sign_extend (m := 64) ((xval u.regs r1.toFin + sign_extend (m := 64) i).truncate 32))) } := by
  have hx := h.xs
  unfold reg; op_eval

/-- a jump that links: `jal rd` -/
theorem exec_jal {u : St} {m} (h : Mach u m) (i : BitVec 21) (rd : BitVec 5) (pc np : BitVec 64)
    (hpc : u.regs.get? .PC = some pc) (hnp : u.regs.get? .nextPC = some np)
    (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
    execute (.Make_instruction_J (.JAL (i, reg rd))) u = .ok (.Retire_Success ())
      { u with regs := xset (u.regs.insert .nextPC (pc + sign_extend (m := 64) i)) rd.toFin np } := by
  have := h.priv; have := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  have a0 := Proven.access0 al; have a1 := Proven.access1 al
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals rfl

def taken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

theorem exec_branch {u : St} {m} (h : Mach u m) (i : BitVec 13) (r2 r1 : BitVec 5) (op : bop)
    (pc : BitVec 64) (hpc : u.regs.get? .PC = some pc)
    (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0) :
    execute (.Make_instruction_B (.BTYPE (i, reg r2, reg r1, op))) u = .ok (.Retire_Success ())
      (if taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin)
       then { u with regs := u.regs.insert .nextPC (pc + sign_extend (m := 64) i) } else u) := by
  have := h.priv; have := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  have a0 := Proven.access0 al; have a1 := Proven.access1 al
  unfold reg
  by_cases c : taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin) = true
  all_goals
    first | rw [if_pos c] | rw [if_neg c]
    cases op <;> simp only [taken, Bool.not_eq_true] at c <;>
      sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
        [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
    all_goals rfl

end Restricted
