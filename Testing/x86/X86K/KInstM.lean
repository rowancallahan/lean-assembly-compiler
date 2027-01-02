/- Kraken-bound: the memory instructions (8-byte load / store / store of 0, byte load / store) for symbolic
registers and displacements. -/
import X86K.KInst
import X86K.KMem
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- the address Kraken computes for `[b + disp32]` -/
theorem addr_eq (d : MachineData) (b : Nat) (f : UInt64) :
    BitVec.ofInt 64 ((d.regs.get64 (x86Reg b)).signed + (imm32B f).toInt) = (rg d b + sx f).toBitVec := by
  rw [← imm32B_sx]
  apply BitVec.eq_of_toInt_eq
  simp [rg, BitVec.toInt_add, BitVec.signed, BitVec.toInt_ofInt]

theorem i_load (s : X86KState) (d b : Nat) (f vl : UInt64) (hd : d < 16) (hb : b < 16)
    (hm : ∀ k < 8, s.core.data.dmem[(rg s.core.data b + sx f).toBitVec + BitVec.ofNat 64 k]? = some (cbyte vl k))
    (hf : FetchIs s (bs (C.e107 [] 139 d.toUInt64 b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 8 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then vl else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_mem 139 d b (Or.inr (Or.inl rfl)) hd hb f s.core.pc rest
  simp only [show ¬ (139 : Nat) = 141 from by decide, ite_false, ite_true] at hdec
  have hl := load8 s.core.data.dmem ((rg s.core.data b).toBitVec + (sx f).toBitVec) vl (by simpa using hm)
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact hdec)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
      load_eq, MachineData.setReg, x86R64, Reg64s.set, x86Mem, AddrExpr.interp, ConstExpr.interp!,
      BitVec.toAddressSize, BitVec.take, addr_eq, hl]
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]
  all_goals (split <;> first | rfl | (apply UInt64.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp) | simp)

macro "kmem" : tactic => `(tactic| (simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp,
  RegOrMem.interp, MachineData.set, load_eq, store_eq, MachineData.setReg, x86R64, Reg64s.set,
  x86Mem, AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take, addr_eq, Reg64s.get, Reg.base,
  Reg.offset, BitVec.drop]))

theorem i_store (s : X86KState) (t b : Nat) (f : UInt64) (ht : t < 16) (hb : b < 16)
    (hm : ∀ k < 8, (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k]?).isSome)
    (hf : FetchIs s (bs (C.e107 [] 137 t.toUInt64 b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.pc = s.core.pc + Int64.ofNat 8 ∧
      s'.core.data.regs = s.core.data.regs ∧
      s'.core.data.dmem = Mem.storeInt s.core.data.dmem ((rg s.core.data b).toBitVec + (sx f).toBitVec) 8
        (rg s.core.data t).toBitVec.toInt := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_mem 137 t b (Or.inr (Or.inr rfl)) ht hb f s.core.pc rest
  simp only [show ¬ (137 : Nat) = 141 from by decide, show ¬ (137 : Nat) = 139 from by decide, ite_false] at hdec
  obtain ⟨i, hl⟩ := load_some8 _ _ hm
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact hdec)]
    kmem
    simp [hl]
    rfl
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem i_store0 (s : X86KState) (b : Nat) (f : UInt64) (hb : b < 16)
    (hm : ∀ k < 8, (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k]?).isSome)
    (hf : FetchIs s (bs (C.e110 [] b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.pc = s.core.pc + Int64.ofNat 12 ∧
      s'.core.data.regs = s.core.data.regs ∧
      s'.core.data.dmem = Mem.storeInt s.core.data.dmem ((rg s.core.data b).toBitVec + (sx f).toBitVec) 8
        (0 : UInt64).toBitVec.toInt := by
  obtain ⟨rest, hf⟩ := hf
  obtain ⟨i, hl⟩ := load_some8 _ _ hm
  have h0 : (imm32B 0).toBitVec = 0 := by decide
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_st0 b hb f _ _)]
    kmem
    simp [hl, h0]
    rfl
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem i_movzx (s : X86KState) (d b : Nat) (f : UInt64) (y : UInt8) (hd : d < 16) (hb : b < 16)
    (hm : s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec]? = some y)
    (hf : FetchIs s (bs (C.e108 [] d.toUInt64 b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 9 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then y.toUInt64 else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hl := load_some1 _ _ y hm
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_movzx d b hd hb f _ _)]
    kmem
    simp [hl]
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]
  all_goals (split <;> first | rfl | (apply UInt64.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp) | simp)

theorem i_stb (s : X86KState) (t b : Nat) (f : UInt64) (ht : t < 16) (hb : b < 16)
    (hm : (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec]?).isSome)
    (hf : FetchIs s (bs (C.e109 [] t.toUInt64 b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.pc = s.core.pc + Int64.ofNat 8 ∧
      s'.core.data.regs = s.core.data.regs ∧
      s'.core.data.dmem = Mem.storeInt s.core.data.dmem ((rg s.core.data b).toBitVec + (sx f).toBitVec) 1
        ((rg s.core.data t).toBitVec.extractLsb' 0 8).toInt := by
  obtain ⟨rest, hf⟩ := hf
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hm
  have hl := load_some1 _ _ y hy
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_stb t b ht hb f _ _)]
    kmem
    simp [hl]
    rfl
  exact ⟨rfl, rfl, rfl, by simp [rg]⟩

end X86K
