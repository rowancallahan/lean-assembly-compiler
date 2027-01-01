-- M1: one `x86K` step per instruction form of the hand-written copy loop (`t_cmp`, `t_load`, `t_store`, ...), `cmpFlags`.
import X86K.KLoad
namespace X86K
open Proven.Top
open Kraken (Labels require_access)
open Kraken.X64 hiding MachineState

@[simp] theorem resolve_req_read (o : Nat → UInt64) (a : BitVec 64) (n : UInt64) (ok : Unit → Effects) (t : Nat) :
    x86Resolve o (require_access require_read_access a n ok) t = x86Resolve o (ok ()) t := by
  unfold require_access; dsimp only; split <;> rfl

@[simp] theorem resolve_req_write (o : Nat → UInt64) (a : BitVec 64) (n : UInt64) (ok : Unit → Effects) (t : Nat) :
    x86Resolve o (require_access require_write_access a n ok) t = x86Resolve o (ok ()) t := by
  unfold require_access; dsimp only; split <;> rfl

/-- the flags `cmp a, b` sets (Kraken's definition) -/
def cmpFlags (a b : BitVec 64) : StatusFlags :=
  StatusFlags.from_result (a - b) (StatusFlags.from_result.Remaining.mk
    ((a - b).unsigned != a.unsigned - b.unsigned)
    (((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned)
    ((a - b).signed != a.signed - b.signed))

theorem cmpFlags_cf (a b : BitVec 64) : (cmpFlags a b).cf = decide (a.toNat < b.toNat) := by
  simp only [cmpFlags, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true]
    have := a.isLt; have := b.isLt
    simp only [bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false]
    have := a.isLt; have := b.isLt
    simp only [bne_eq_false_iff_eq]; omega

theorem t_cmp (s : X86KState) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x48,0x39,0xF1] ++ rest) :
    x86K.step s = some { s with core := ⟨{ s.core.data with
      status := cmpFlags s.core.data.regs.rcx.toBitVec s.core.data.regs.rsi.toBitVec }, s.core.pc + 3⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.reg (.low .rsi .W64))), 3, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, Reg64s.get, Reg64s.get64, Reg.base,
    Reg.offset, BitVec.drop, BitVec.take, cmpFlags]
  rfl

theorem t_load (s : X86KState) (rest : List UInt8) (b : UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x4C,0x0F,0xB6,0x8C,0x20,0,0,0,0] ++ rest)
    (hm : s.core.data.dmem[s.core.data.regs.rax.toBitVec]? = some b) :
    x86K.step s = some { s with core := ⟨s.core.data.setReg (.low .r9 .W64) (BitVec.setWidth 64 b.toBitVec), s.core.pc + 9⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.movzx (w' := .W8) (.reg (.low .r9 .W64)) (.mem (x86Mem 0 0))), 9, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, load_eq, x86Mem, x86Reg,
    AddrExpr.interp, Mem.loadInt, Mem.loadBytes, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take, BitVec.signed,
    Reg64s.get64, hm, Int.ofBytes, MachineData.set, x86Resolve]
  rfl

/-- a byte store of the low byte of `v` -/
def stB (m : DataMem) (a : BitVec 64) (regs : Reg64s) : DataMem := Mem.storeInt m a 1 (regs.get (.low .r9 .W8)).toInt

theorem t_store (s : X86KState) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x44,0x88,0x8C,0x20,0,0,0,0] ++ rest)
    (b : UInt8) (hm : s.core.data.dmem[s.core.data.regs.rax.toBitVec]? = some b) :
    x86K.step s = some { s with core := ⟨{ s.core.data with dmem := stB s.core.data.dmem s.core.data.regs.rax.toBitVec s.core.data.regs }, s.core.pc + 8⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W8 (.mov (.mem (x86Mem 0 0)) (.reg (.low .r9 .W8))), 8, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, store_eq, MachineData.set,
    x86Mem, x86Reg, AddrExpr.interp, Mem.loadInt, Mem.loadBytes, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take, BitVec.signed,
    Reg64s.get64, hm, Int.ofBytes, MachineData.set, x86Resolve]
  rfl

theorem t_movi (s : X86KState) (rest : List UInt8) (r : Reg64) (m : UInt8)
    (hr : (r = .rcx ∧ m = 0xC1) ∨ (r = .rdi ∧ m = 0xC7))
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x48,0xC7,m,0,0,0,0] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data.setReg (.low r .W64) 0, s.core.pc + 7⟩ } := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [step_of (d := ⟨.regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.imm (.int64 0))), 7, 0⟩) (by rw [hf]; rfl)]
    simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, MachineData.set, ConstExpr.interp!]
    rfl

theorem t_jae (s : X86KState) (rest : List UInt8) (rel : Int64) (r0 r1 r2 r3 : UInt8) (hrel : x86Imm32 r0 r1 r2 r3 = rel)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x0F,0x83,r0,r1,r2,r3] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data,
      if s.core.data.status.cf then s.core.pc + 6 else s.core.pc + 6 + rel⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.jcc .nc "t"), 6, s.core.pc + 6 + rel⟩) (by rw [hf, ← hrel]; rfl)]
  cases h : s.core.data.status.cf <;>
    simp [x86Resolve, Instr.interp, Operation.interp, CondCode.interp, Labels.label!, h] <;> rfl

theorem t_movrr (s : X86KState) (rest : List UInt8) (rex m : UInt8) (d r : Reg64)
    (hr : (rex = 0x48 ∧ m = 0xF8 ∧ d = .rax ∧ r = .rdi) ∨ (rex = 0x4C ∧ m = 0xC0 ∧ d = .rax ∧ r = .r8))
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [rex,0x89,m] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data.setReg (.low d .W64) (s.core.data.regs.get64 r), s.core.pc + 3⟩ } := by
  rcases hr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rw [step_of (d := ⟨.regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.reg (.low _ .W64))), 3, 0⟩) (by rw [hf]; rfl)]
    simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, Reg64s.get,
      Reg.base, Reg.offset, BitVec.drop, BitVec.take]
    rfl

/-- the flags `add` sets (Kraken's definition; `a` is the source, `b` the destination) -/
def addFlags (a b : BitVec 64) : StatusFlags :=
  StatusFlags.from_result (a + b) (StatusFlags.from_result.Remaining.mk
    ((a + b).unsigned != a.unsigned + b.unsigned)
    (((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned)
    ((a + b).signed != a.signed + b.signed))

theorem t_add (s : X86KState) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x48,0x01,0xC8] ++ rest) :
    x86K.step s = some { s with core := ⟨({ s.core.data with
      status := addFlags (s.core.data.regs.get64 .rcx) (s.core.data.regs.get64 .rax) }).setReg (.low .rax .W64)
      (s.core.data.regs.get64 .rcx + s.core.data.regs.get64 .rax), s.core.pc + 3⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rcx .W64))), 3, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, Reg64s.get,
    Reg.base, Reg.offset, BitVec.drop, BitVec.take, addFlags]
  rfl

theorem t_lea (s : X86KState) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x48,0x8D,0x8C,0x21,1,0,0,0] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data.setReg (.low .rcx .W64) (s.core.data.regs.get64 .rcx + 1),
      s.core.pc + 8⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.lea (.low .rcx .W64) (x86Mem 1 1)), 8, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, x86Mem, x86Reg, AddrExpr.interp, ConstExpr.interp!,
    BitVec.toAddressSize, BitVec.take, BitVec.signed]
  have h1 : BitVec.ofInt 64 (BitVec.toInt (s.core.data.regs.get64 Reg64.rcx) + 1) = s.core.data.regs.get64 Reg64.rcx + 1#64 := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]; rfl
  rw [h1]
  rfl

theorem t_jmp (s : X86KState) (rest : List UInt8) (rel : Int64) (r0 r1 r2 r3 : UInt8) (hrel : x86Imm32 r0 r1 r2 r3 = rel)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0xE9,r0,r1,r2,r3] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data, s.core.pc + 5 + rel⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.jmp (.rel (.int64 rel))), 5, 0⟩) (by rw [hf, ← hrel]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!]
  rfl

theorem t_jmpr (s : X86KState) (rest : List UInt8)
    (hf : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [0x41,0xFF,0xE7] ++ rest) :
    x86K.step s = some { s with core := ⟨s.core.data, Int64.ofBitVec (s.core.data.regs.get64 .r15)⟩ } := by
  rw [step_of (d := ⟨.regular .W64 .W64 (.jmp (.reg (.low .r15 .W64))), 3, 0⟩) (by rw [hf]; rfl)]
  simp [x86Resolve, Instr.interp, Operation.interp, RelRegOrMem.interp, Reg64s.get, Reg.base, Reg.offset, BitVec.drop,
    BitVec.take]
  rfl

end X86K
