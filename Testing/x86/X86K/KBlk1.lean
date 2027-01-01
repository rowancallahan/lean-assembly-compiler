/- Kraken-bound, layer 3: the single-instruction blocks of `X86Sem` on `x86K`. -/
import X86K.KBase
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- the decoder's imm32 field, as the 64-bit value Kraken computes, is `sx` -/
theorem imm32B_sx (vl : UInt64) : UInt64.ofBitVec (imm32B vl).toBitVec = sx vl := by
  apply UInt64.toNat_inj.1
  have e : ((vl &&& C.e_6).toUInt8.toNat + 2 ^ 8 * ((vl >>> 8) &&& C.e_6).toUInt8.toNat +
      2 ^ 16 * ((vl >>> 16) &&& C.e_6).toUInt8.toNat + 2 ^ 24 * ((vl >>> 24) &&& C.e_6).toUInt8.toNat) = vl.toNat % 2 ^ 32 := by
    have a8 : ∀ x : Nat, x &&& 255 = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
    simp [C.e_6, UInt64.toNat_shiftRight, a8, Nat.shiftRight_eq_div_pow]
    omega
  simp only [imm32B, x86Imm32, e]
  unfold sx
  split <;> rename_i h <;> simp [BitVec.toInt, Int64.toBitVec_ofInt] <;> omega

/-- the observation after a block of `n` bytes that wrote register `d` (and maybe flags / xmm) -/
theorem obs_set (s s' : X86KState) (n d : Nat) (hd : d < 16) (vl : BitVec 64) (hc : s'.code = s.code)
    (hpc : s'.core.pc = s.core.pc + Int64.ofNat n) (hdm : s'.core.data.dmem = s.core.data.dmem)
    (hr : ∀ k < 16, rg s'.core.data k = if k = d then UInt64.ofBitVec vl else rg s.core.data k) :
    x86K.observe s' = setRegX (x86K.observe s) n d (UInt64.ofBitVec vl) := by
  show (⟨_, _, _⟩ : Proven.Top.MachineState) = ⟨_, _, _⟩
  congr 1
  · rw [hpc, pcU_add]; rfl
  · funext k
    show (if k < 16 then rg _ k else 0) = if k = d then _ else (if k < 16 then rg _ k else 0)
    by_cases hk : k < 16
    · rw [ite_eq_left hk, ite_eq_left hk, hr k hk]
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (by omega)]
  · funext a
    show (match s'.code a with | some b => some b | none => s'.core.data.dmem[a.toBitVec]?) =
      (match s.code a with | some b => some b | none => s.core.data.dmem[a.toBitVec]?)
    rw [hc, hdm]

theorem kMovI (s : X86KState) (d : Nat) (vl : UInt64) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e112 [] 199 0 d.toUInt64 vl))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e112 [] 199 0 d.toUInt64 vl)).length s (setRegX (x86K.observe s) 7 d (sx vl)) := by
  have hc := block_code hB
  have hf := fetch_app (code := s.code) (pc := UInt64.ofBitVec s.core.pc.toBitVec) (by simp [bs]) hc
  have hst : x86K.step s = some { s with core := ⟨s.core.data.setReg (x86R64 d) (imm32B vl).toBitVec,
      s.core.pc + Int64.ofNat 7⟩ } := by
    rw [step_of (d := dW (.mov (.reg (x86R64 d)) (.imm (.int64 (imm32B vl)))) 7)
      (by rw [hf]; exact dec_movI 199 0 d (Or.inl ⟨rfl, rfl⟩) hd vl _ _)]
    simp [dW, x86Resolve, Instr.interp, Operation.interp, Operand.interp, MachineData.set, ConstExpr.interp!]
    rfl
  refine ⟨_, RunsIn.one (M := x86K) (by blen) hst, trivial, ?_, keep_of rfl (fun _ h => h)⟩
  rw [← imm32B_sx]
  exact obs_set s _ 7 d hd _ rfl rfl rfl (fun k hk => rg_setReg _ d k hd hk _)

end X86K
