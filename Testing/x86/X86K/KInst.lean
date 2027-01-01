/- Kraken-bound: one instruction of each register form on `x86K`, for symbolic registers: the step exists, keeps the
code / data memory / xmm registers (`Same`), and changes the registers (`rg`) as stated. -/
import X86K.KBase
import X86K.KBlk1
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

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

theorem rgs (regs : Reg64s) (t n : Nat) (ht : t < 16) (hn : n < 16) (vl : BitVec 64) :
    UInt64.ofBitVec ((regs.set64 (x86Reg t) vl).get64 (x86Reg n)) =
      if n = t then UInt64.ofBitVec vl else UInt64.ofBitVec (regs.get64 (x86Reg n)) := by
  rw [get64_set64]
  by_cases e : n = t
  · subst e; simp
  · rw [ite_eq_right (fun q => e (x86Reg_inj n hn t ht q.symm)), ite_eq_right e]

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

/-- `jl` after `cmp x, y` (SF ≠ OF) is J's `blt`: the unsigned `<` of the operands biased by 2^63 -/
theorem lt_sub (x y : UInt64) :
    ((x.toBitVec - y.toBitVec).msb != (BitVec.signed (x.toBitVec - y.toBitVec) != x.toBitVec.signed - y.toBitVec.signed)) =
      decide ((x + 9223372036854775808).toNat < (y + 9223372036854775808).toNat) := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have bne_dec : ∀ (i j : Int), (i != j) = decide (i ≠ j) := fun i j => by by_cases h : i = j <;> simp [h]
  simp only [BitVec.signed, bne_dec]
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_sub, UInt64.toNat_toBitVec, UInt64.toNat_add, UInt64.toNat_ofNat]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  generalize x.toNat = a at *; generalize y.toNat = b at *
  omega

theorem i_cmp (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16)
    (hf : FetchIs s (bs (C.e106 [] 57 b.toUInt64 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧ (∀ k < 16, rg s'.core.data k = rg s.core.data k) ∧
      s'.core.data.status.cf = decide ((rg s.core.data d).toNat < (rg s.core.data b).toNat) ∧
      s'.core.data.status.zf = (rg s.core.data d == rg s.core.data b) ∧
      (s'.core.data.status.sf != s'.core.data.status.of) =
        decide ((rg s.core.data d + 9223372036854775808).toNat < (rg s.core.data b + 9223372036854775808).toNat) := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_rr 57 b d (by decide) hb hd _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k _ => rfl, ?_, ?_, ?_⟩
  · simp only [StatusFlags.from_result, rg_ofBitVec, cf_sub]
  · simp only [StatusFlags.from_result, rg_ofBitVec, BitVec.zero]
    exact sub_beq _ _
  · simp only [StatusFlags.from_result, rg_ofBitVec, lt_sub]

theorem i_cmpI (s : X86KState) (d : Nat) (vl : UInt64) (hd : d < 16) (hf : FetchIs s (bs (C.e112 [] 129 7 d.toUInt64 vl))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 7 ∧ (∀ k < 16, rg s'.core.data k = rg s.core.data k) ∧
      s'.core.data.status.cf = decide ((rg s.core.data d).toNat < (sx vl).toNat) ∧
      s'.core.data.status.zf = (rg s.core.data d == sx vl) ∧
      (s'.core.data.status.sf != s'.core.data.status.of) =
        decide ((rg s.core.data d + 9223372036854775808).toNat < (sx vl + 9223372036854775808).toNat) := by
  obtain ⟨rest, hf⟩ := hf
  have hb : (imm32B vl).toBitVec = (sx vl).toBitVec := by rw [← imm32B_sx]
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_movI 129 7 d (Or.inr ⟨rfl, rfl⟩) hd vl _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k _ => rfl, ?_, ?_, ?_⟩
  · simp only [StatusFlags.from_result, rg_ofBitVec, hb, cf_sub]
  · simp only [StatusFlags.from_result, rg_ofBitVec, hb, BitVec.zero]
    exact sub_beq _ _
  · simp only [StatusFlags.from_result, rg_ofBitVec, hb, lt_sub]

theorem i_imul (s : X86KState) (d b : Nat) (hd : d < 16) (hb : b < 16) (hf : FetchIs s (bs (C.e130 [] d.toUInt64 b.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 4 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then rg s.core.data d * rg s.core.data b else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_imul d b hd hb _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]
  split <;> rfl

theorem i_neg (s : X86KState) (d : Nat) (hd : d < 16) (hf : FetchIs s (bs (C.e111 [] 247 3 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then 0 - rg s.core.data d else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_grp 247 3 d (Or.inl ⟨rfl, rfl⟩) hd _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]
  split
  · apply UInt64.toBitVec_inj.1; simp
  · rfl

theorem i_lea (s : X86KState) (d b : Nat) (f : UInt64) (hd : d < 16) (hb : b < 16)
    (hf : FetchIs s (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 8 ∧ s'.core.data.status = s.core.data.status ∧
      ∀ k < 16, rg s'.core.data k = if k = d then rg s.core.data b + sx f else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_mem 141 d b (Or.inl rfl) hd hb f s.core.pc rest
  simp only [ite_eq_left rfl] at hdec
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact hdec)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, MachineData.setReg, x86R64, Reg64s.set, x86Mem,
      AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take]
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  intro k hk
  simp only [rg, rgs _ d k hd hk]
  split
  · rw [← imm32B_sx]
    apply UInt64.toBitVec_inj.1
    simp only [UInt64.toBitVec_add]
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_add, BitVec.signed, BitVec.toInt_ofInt]
  · rfl

theorem cnt_eq (x : Nat) : (x % 256 &&& 63) = x % 64 := by
  have a6 : ∀ y : Nat, y &&& 63 = y % 64 := fun y => Nat.and_two_pow_sub_one_eq_mod y 6
  rw [a6]; omega

theorem shl_u (a c : UInt64) : UInt64.ofBitVec (a.toBitVec <<< (c.toNat % 64)) = a <<< c := by
  apply UInt64.toBitVec_inj.1; simp [UInt64.toBitVec_shiftLeft]

theorem shr_u (a c : UInt64) : UInt64.ofBitVec (a.toBitVec >>> (c.toNat % 64)) = a >>> c := by
  apply UInt64.toBitVec_inj.1; simp [UInt64.toBitVec_shiftRight]

macro "kshift" : tactic => `(tactic| (simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp,
  RegOrMem.interp, MachineData.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, MachineData.setReg,
  x86R64, Reg64s.set, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, cnt_eq]))

theorem i_shcl (s : X86KState) (x d : Nat) (hx : x = 4 ∨ x = 5) (hd : d < 16)
    (hf : FetchIs s (bs (C.e111 [] 211 x.toUInt64 d.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 3 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then
        (if x = 4 then rg s.core.data d <<< rg s.core.data 1 else rg s.core.data d >>> rg s.core.data 1)
        else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_grp 211 x d (Or.inr ⟨rfl, hx⟩) hd s.core.pc rest
  have hr1 : s.core.data.regs.rcx = rg s.core.data 1 := rfl
  have hlt : s.core.data.regs.rcx.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rcases hx with rfl | rfl <;>
  · by_cases h0 : s.core.data.regs.rcx.toNat % 64 = 0 <;> by_cases h1 : s.core.data.regs.rcx.toNat % 64 = 1 <;>
    · apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [step_of (by rw [hf]; exact hdec)]
        kshift
        simp [h0, h1, hlt, x86Resolve]
        rfl
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      intro k hk
      simp only [rg, rgs _ d k hd hk]
      split
      · apply UInt64.toBitVec_inj.1
        have e1 : x86Reg 1 = .rcx := rfl
        simp [e1, Reg64s.get64, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, h0, h1]
      · rfl

theorem i_shI (s : X86KState) (x d k0 : Nat) (hx : x = 4 ∨ x = 5) (hd : d < 16) (hk0 : k0 < 64)
    (hf : FetchIs s (bs (C.e113 [] x.toUInt64 d.toUInt64 k0.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 4 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then
        (if x = 4 then rg s.core.data d <<< k0.toUInt64 else rg s.core.data d >>> k0.toUInt64)
        else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_shI x d k0 hx hd hk0 s.core.pc rest
  have hc : (Int64.ofNat k0).toBitVec.toNat % 256 % 64 = k0 := by simp; omega
  rcases hx with rfl | rfl <;>
  · by_cases h0 : k0 = 0 <;> by_cases h1 : k0 = 1 <;> (try (exfalso; omega)) <;>
    · apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [step_of (by rw [hf]; exact hdec)]
        kshift
        simp only [Nat.mod_eq_of_lt hk0, h0, h1, x86Resolve, ite_false, ite_true, hk0]
        all_goals (try simp [x86Resolve])
        all_goals rfl
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      intro k hk
      simp only [rg, rgs _ d k hd hk]
      split
      · apply UInt64.toBitVec_inj.1
        have e : k0.toUInt64.toNat % 64 = k0 := by simp; omega
        simp [hc, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, e, h0, h1, Nat.mod_eq_of_lt hk0]
      · rfl

/-! ## jumps -/

theorem i_jcc (s : X86KState) (c : Nat) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12) (vl : UInt64)
    (hf : FetchIs s (bs (C.e114 [] c.toUInt64 vl))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.data = s.core.data ∧
      s'.core.pc = (if (x86Cond c).interp s.core.data.status then s.core.pc + 6 + imm32B vl else s.core.pc + 6) := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_jcc c hc vl s.core.pc rest
  cases h : (x86Cond c).interp s.core.data.status <;>
  · apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [step_of (by rw [hf]; exact hdec)]
      simp [x86Resolve, Instr.interp, Operation.interp, Labels.label!, h]
      rfl
    refine ⟨rfl, rfl, ?_⟩
    simp

theorem i_jmp (s : X86KState) (vl : UInt64) (hf : FetchIs s (bs (C.e103 (bpush [] 233) vl))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.data = s.core.data ∧
      s'.core.pc = s.core.pc + 5 + imm32B vl := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_jmp vl _ _)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!]
    rfl
  exact ⟨rfl, rfl, rfl⟩

theorem i_jmpR (s : X86KState) (t : Nat) (ht : t < 16) (hf : FetchIs s (bs (C.e116 [] t.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.data = s.core.data ∧
      UInt64.ofBitVec s'.core.pc.toBitVec = rg s.core.data t := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_jmpR t ht _ _)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, RelRegOrMem.interp, Reg64s.get, Reg.base, Reg.offset,
      BitVec.drop, BitVec.take, x86R64]
    rfl
  exact ⟨rfl, rfl, by simp [rg]⟩

theorem i_leaRip (s : X86KState) (t : Nat) (ht : t < 16)
    (hf : FetchIs s (bs (C.e103 (C.e132 [] (C.e104 t.toUInt64 0) 141 (C.e105 0 t.toUInt64 5)) 5))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 7 ∧
      ∀ k < 16, rg s'.core.data k = if k = t then UInt64.ofBitVec s.core.pc.toBitVec + 12 else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_leaRip t ht _ _)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, MachineData.setReg, x86R64, Reg64s.set,
      AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take]
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k hk
  simp only [rg, rgs _ t k ht hk]
  split
  · apply UInt64.toBitVec_inj.1
    have e5 : imm32B 5 = 5 := by decide
    simp [e5]
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, BitVec.toInt_add]
    congr 1; omega
  · rfl

/-! ## xmm spills -/

/-- the low 64 bits of xmm `k` -/
def xv (d : MachineData) (k : Nat) : UInt64 := UInt64.ofBitVec (BitVec.extractLsb' 0 64 (d.zmms.get (x86Xmm k)))

theorem ext64 (vl : BitVec 64) : BitVec.extractLsb' 0 64 ((BitVec.setWidth 512 vl).take 128) = vl := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.take]; have := vl.isLt; omega

theorem xv_set (d : MachineData) (k k' : Nat) (hk : 0 < k ∧ k < 8) (hk' : 0 < k' ∧ k' < 8) (vl : BitVec 64) :
    xv (d.setAvxReg (x86Xmm k) (vl.zeroExtend 128)) k' = if k' = k then UInt64.ofBitVec vl else xv d k' := by
  have e1 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have e2 : k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 ∨ k' = 6 ∨ k' = 7 := by omega
  rcases e1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [xv, x86Xmm, MachineData.setAvxReg, RegZmms.set, RegZmms.get, RegZmms.set512, RegZmms.get512, AvxReg.base, ext64]

theorem i_vmovIn (s : X86KState) (k t : Nat) (hk : 0 < k ∧ k < 8) (ht : t < 16)
    (hf : FetchIs s (bs (C.e115 [] 110 k.toUInt64 t.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.pc = s.core.pc + Int64.ofNat 5 ∧
      s'.core.data.regs = s.core.data.regs ∧ s'.core.data.dmem = s.core.data.dmem ∧
      ∀ k', 0 < k' ∧ k' < 8 → xv s'.core.data k' = if k' = k then rg s.core.data t else xv s.core.data k' := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_vmov 110 k t (Or.inl rfl) hk ht s.core.pc rest
  simp only [ite_true] at hdec
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact hdec)]
    simp [x86Resolve, Instr.interp, AvxOperation.interp, RegOrMem.interp, Reg64s.get, Reg.base, Reg.offset,
      BitVec.drop, BitVec.take, x86R64]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, fun k' hk' => ?_⟩
  have := xv_set s.core.data k k' hk hk' (s.core.data.regs.get64 (x86Reg t))
  simpa [rg] using this

theorem i_vmovOut (s : X86KState) (t k : Nat) (hk : 0 < k ∧ k < 8) (ht : t < 16)
    (hf : FetchIs s (bs (C.e115 [] 126 k.toUInt64 t.toUInt64))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 5 ∧
      ∀ k' < 16, rg s'.core.data k' = if k' = t then xv s.core.data k else rg s.core.data k' := by
  obtain ⟨rest, hf⟩ := hf
  have hdec := dec_vmov 126 k t (Or.inr rfl) hk ht s.core.pc rest
  simp only [show ¬ (126 : Nat) = 110 from by decide, ite_false] at hdec
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact hdec)]
    simp [x86Resolve, Instr.interp, AvxOperation.interp, MachineData.set, MachineData.setReg, x86R64, Reg64s.set]
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k' hk' => ?_⟩
  simp only [rg, rgs _ t k' ht hk']
  split <;> rfl

theorem i_movI (s : X86KState) (d : Nat) (vl : UInt64) (hd : d < 16) (hf : FetchIs s (bs (C.e112 [] 199 0 d.toUInt64 vl))) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 7 ∧
      ∀ k < 16, rg s'.core.data k = if k = d then sx vl else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · rw [step_of (by rw [hf]; exact dec_movI 199 0 d (Or.inl ⟨rfl, rfl⟩) hd vl _ _)]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k hk => ?_⟩
  simp only [rg, rgs _ d k hd hk]
  split
  · exact imm32B_sx vl
  · rfl

end X86K
