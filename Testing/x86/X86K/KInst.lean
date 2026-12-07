/- Kraken-bound: one instruction of each register form on `x86K`, for symbolic registers: the step exists, keeps the
code / data memory / xmm registers (`Same`), and changes the registers (`rg`) as stated. -/
import X86K.KBase
import X86K.KBlk1
set_option autoImplicit false
namespace X86K
open Proven.Top JT

/-- what an instruction of `n` bytes keeps -/
structure Same (s s' : X86KState) (n : Nat) : Prop where
  code : s'.code = s.code
  pc : s'.core.pc = s.core.pc + Int64.ofNat n
  dmem : s'.core.data.dmem = s.core.data.dmem
  zmms : s'.core.data.zmms = s.core.data.zmms

/-- the fetch at the pc -/
abbrev FetchIs (s : X86KState) (I : List UInt8) : Prop :=
  ∃ rest, x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = I ++ rest

macro "kexec" : tactic => `(tactic| (simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp,
  RegOrMem.interp, MachineData.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, ConstExpr.interp!,
  MachineData.setReg, x86R64, Reg64s.set]))

theorem rgs (regs : Reg64s) (t n : Nat) (ht : t < 16) (hn : n < 16) (v : BitVec 64) :
    UInt64.ofBitVec ((regs.set64 (x86Reg t) v).get64 (x86Reg n)) =
      if n = t then UInt64.ofBitVec v else UInt64.ofBitVec (regs.get64 (x86Reg n)) := by
  rw [get64_set64]
  by_cases e : n = t
  · subst e; simp
  · rw [if_neg (fun q => e (x86Reg_inj n hn t ht q.symm)), if_neg e]

theorem rg_ofBitVec (d : MachineData) (n : Nat) : (d.regs.get64 (x86Reg n)) = (rg d n).toBitVec := rfl

theorem i_mov (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16) (hf : FetchIs s (bs (C.e106 [] 137 b.toUInt64 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧ s'.core.data.status = s.core.data.status ∧
      ∀ k < 16, rg s'.core.data k = if k = d then rg s.core.data b else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  refine ⟨?s', ?h1, ?h2⟩
  case h1 =>
    rw [step_of (by rw [hf]; exact dec_rr 137 b d (Or.inl rfl) hb hd _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]

theorem opX_bv (p : Nat) (a b : UInt64) (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49) :
    UInt64.ofBitVec (if p = 1 then b.toBitVec + a.toBitVec else if p = 9 then a.toBitVec ||| b.toBitVec
      else if p = 33 then a.toBitVec &&& b.toBitVec else if p = 41 then a.toBitVec - b.toBitVec
      else a.toBitVec ^^^ b.toBitVec) = opX p a b := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [opX] <;> (try rw [UInt64.add_comm]) <;> rfl

theorem i_alu (s : X86KState) (p b d : Nat) (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49) (hb : b < 16) (hd : d < 16)
    (hf : FetchIs s (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then opX p (rg s.core.data d) (rg s.core.data b) else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_rr p b d (by omega) hb hd s.core.pc rest
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  · apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [step_of (by rw [hf]; exact hdec)]
      kexec
      rfl
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    intro k hk
    simp only [rg, rgs _ d k hd hk]
    split <;> simp [opX] <;> first | rfl | exact UInt64.add_comm _ _

theorem sub_beq (x y : UInt64) : ((x.toBitVec - y.toBitVec) == 0#64) = (x == y) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  constructor
  · intro h; apply UInt64.toNat_inj.1
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this
    have := x.toNat_lt; have := y.toNat_lt; omega
  · intro h; subst h; simp

theorem cf_sub (x y : UInt64) : (BitVec.unsigned (x.toBitVec - y.toBitVec) != x.toBitVec.unsigned - y.toBitVec.unsigned) =
    decide (x.toNat < y.toNat) := by
  have := cmpFlags_cf x.toBitVec y.toBitVec
  simp only [cmpFlags, StatusFlags.from_result] at this
  simpa using this

theorem i_cmp (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16)
    (hf : FetchIs s (bs (C.e106 [] 57 b.toUInt64 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧ (∀ k < 16, rg s'.core.data k = rg s.core.data k) ∧
      s'.core.data.status.cf = decide ((rg s.core.data d).toNat < (rg s.core.data b).toNat) ∧
      s'.core.data.status.zf = (rg s.core.data d == rg s.core.data b) := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_rr 57 b d (by decide) hb hd _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k _ => rfl, ?_, ?_⟩
  · simp only [StatusFlags.from_result, rg_ofBitVec, cf_sub]
  · simp only [StatusFlags.from_result, rg_ofBitVec, BitVec.zero]
    exact sub_beq _ _

theorem i_cmpI (s : X86KState) (d : Nat) (v : UInt64) (hd : d < 16) (hf : FetchIs s (bs (C.e112 [] 129 7 d.toUInt64 v))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 7 ∧ (∀ k < 16, rg s'.core.data k = rg s.core.data k) ∧
      s'.core.data.status.cf = decide ((rg s.core.data d).toNat < (sx v).toNat) ∧
      s'.core.data.status.zf = (rg s.core.data d == sx v) := by
  obtain ⟨rest, hf⟩ := hf
  have hb : (imm32B v).toBitVec = (sx v).toBitVec := by rw [← imm32B_sx]
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_movI 129 7 d (Or.inr ⟨rfl, rfl⟩) hd v _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k _ => rfl, ?_, ?_⟩
  · simp only [StatusFlags.from_result, rg_ofBitVec, hb, cf_sub]
  · simp only [StatusFlags.from_result, rg_ofBitVec, hb, BitVec.zero]
    exact sub_beq _ _

end X86K
