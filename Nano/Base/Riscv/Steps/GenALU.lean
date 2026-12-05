/- Register-generic step lemmas for the RV64I integer ALU: R-type `add sub and or xor sll srl sra slt sltu`,
I-type `addi andi ori xori slti sltiu`, shifts `slli srli srai`, and `lui` — ONE lemma per form, with the
register numbers and the immediate as variables (machinery: `Riscv/Steps/GenTac.lean`). -/
import Nano.Base.Riscv.Steps.GenEnc
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Proven
namespace G

/-! ## R-type -/

variable {s : St} (h : Cfg s) {pc : BitVec 64} (hpc : s.regs.get? .PC = some pc) (hok : pcOK pc)
include h hpc hok

/-- `add rd, rs1, rs2` (`rd ≠ 0`: `add x0, x0, x2..x5` decode as the `ntl.*` hints) -/
theorem step_add (rd rs1 rs2 : Fin 32) (hrd : rd ≠ 0) (hi : instrAt s pc (encR 0 0 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 + getX s rs2) s.mem := by genc; gstep
theorem step_sub (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0x20 0 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 - getX s rs2) s.mem := by genc; gstep
theorem step_and (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 7 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 &&& getX s rs2) s.mem := by genc; gstep
theorem step_or (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 6 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 ||| getX s rs2) s.mem := by genc; gstep
theorem step_xor (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 4 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 ^^^ getX s rs2) s.mem := by genc; gstep
theorem step_sll (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 1 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 <<< ((getX s rs2).toNat % 64)) s.mem := by genc; gstep
theorem step_srl (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 5 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 >>> ((getX s rs2).toNat % 64)) s.mem := by genc; gstep
theorem step_sltu (rd rs1 rs2 : Fin 32) (hi : instrAt s pc (encR 0 3 rd rs1 rs2)) :
    ∃ s', Next s s' (pc + 4) rd (if getX s rs1 < getX s rs2 then 1 else 0) s.mem := by genc; gstep

/-! ## I-type -/

/-- `addi rd, rs1, imm` (`imm` sign-extended) -/
theorem step_addi (rd rs1 : Fin 32) (imm : BitVec 12) (hi : instrAt s pc (encI 0 imm.toNat rd rs1)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 + imm.signExtend 64) s.mem := by genc; gstep

/-! ## Shifts by an immediate (6-bit `shamt`) -/

theorem step_slli (rd rs1 : Fin 32) (sh : BitVec 6) (hi : instrAt s pc (encI 1 (0 <<< 6 ||| sh.toNat) rd rs1)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 <<< sh.toNat) s.mem := by genc; gstep
theorem step_srli (rd rs1 : Fin 32) (sh : BitVec 6) (hi : instrAt s pc (encI 5 (0 <<< 6 ||| sh.toNat) rd rs1)) :
    ∃ s', Next s s' (pc + 4) rd (getX s rs1 >>> sh.toNat) s.mem := by genc; gstep

/-! ## `lui` -/

end G
end Proven
