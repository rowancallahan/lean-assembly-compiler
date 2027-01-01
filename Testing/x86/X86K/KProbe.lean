-- Probe: one Kraken step of `mov r64, r64` for symbolic registers (`k_movrr`). Used by no other file.
import X86K.KDec
set_option autoImplicit false
namespace X86K
open Proven.Top
open Kraken (Labels)
open Kraken.X64 hiding MachineState

theorem k_movrr (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = bs (C.e106 [] 137 b.toUInt64 d.toUInt64) ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data.setReg (x86R64 d) (s.core.data.regs.get64 (x86Reg b)), s.core.pc + 3⟩ } := by
  rw [step_of (d := dW (.mov (.reg (x86R64 d)) (.reg (x86R64 b))) 3) (by rw [hf]; exact dec_rr 137 b d (Or.inl rfl) hb hd _ _)]
  simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, Reg64s.get,
    Reg.base, Reg.offset, BitVec.drop, BitVec.take, x86R64]
  rfl

end X86K
