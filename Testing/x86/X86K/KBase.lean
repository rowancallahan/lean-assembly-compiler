/- Kraken-bound, layer 2: the shared facts of the block proofs on `x86K`: the register view `rg`, the observation of a
state, the code bytes of a block from `BlockAt` (the bytes `observe` shows are code bytes when they are executable),
the fetch of one instruction inside a block, `GoesK` from a run that keeps the code and the data memory's addresses. -/
import X86K.KDec
import X86K.M1Top
import X86K.XImg
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- the register `n` (< 16) of Kraken's data -/
def rg (d : MachineData) (n : Nat) : UInt64 := UInt64.ofBitVec (d.regs.get64 (x86Reg n))

theorem x86Reg_inj : ∀ n < 16, ∀ m < 16, x86Reg n = x86Reg m → n = m := by decide

theorem get64_set64 (regs : Reg64s) (r r' : Reg64) (vl : BitVec 64) :
    (regs.set64 r vl).get64 r' = if r = r' then vl else regs.get64 r' := by
  cases r <;> cases r' <;> simp [Reg64s.set64, Reg64s.get64]

theorem rg_setReg (d : MachineData) (t n : Nat) (ht : t < 16) (hn : n < 16) (vl : BitVec 64) :
    rg (d.setReg (x86R64 t) vl) n = if n = t then UInt64.ofBitVec vl else rg d n := by
  unfold rg
  show UInt64.ofBitVec ((d.regs.set64 (x86Reg t) vl).get64 (x86Reg n)) = _
  rw [get64_set64]
  by_cases e : n = t
  · subst e; simp
  · rw [ite_eq_right (fun q => e (x86Reg_inj n hn t ht q.symm)), ite_eq_right e]

theorem obs_rg (s : X86KState) (n : Nat) : (x86K.observe s).register n = if n < 16 then rg s.core.data n else 0 := rfl

theorem obs_mem (s : X86KState) (a : UInt64) :
    (x86K.observe s).memory a = match s.code a with | some b => some b | none => s.core.data.dmem[a.toBitVec]? := rfl

/-- **the block's bytes are in the code map** -/
theorem block_code {s : X86KState} {B : List UInt8} (h : BlockAt x86K X86Executable s B) :
    CodeAt s (UInt64.ofBitVec s.core.pc.toBitVec) B := by
  obtain ⟨-, hb, hx, hn⟩ := h
  intro i hi
  have hX := hx i hi
  simp only [X86Executable] at hX
  rw [obs_pc] at hX hb
  have hm := hb i hi
  have e : UInt64.ofBitVec s.core.pc.toBitVec + i.toUInt64 = UInt64.ofNat ((UInt64.ofBitVec s.core.pc.toBitVec).toNat + i) := by
    rw [add_ofNat]
  rw [e]
  rw [obs_code hX] at hm
  exact hm

/-- the fetch of the instruction `I` at offset `P.length` of a block `P ++ I ++ Q` -/
theorem fetch_in {s0 s : X86KState} {P I Q : List UInt8} (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (P ++ I ++ Q))
    (hs : s.code = s0.code) (hpc : s.core.pc = s0.core.pc + Int64.ofNat P.length) (hI : I.length ≤ 16) :
    x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = I ++ fetchRest s.code (UInt64.ofBitVec s.core.pc.toBitVec) I.length := by
  apply fetch_app hI
  intro i hi
  rw [hs, hpc, pcU_add]
  have := hc (P.length + i) (by simp; omega)
  rw [show (UInt64.ofBitVec s0.core.pc.toBitVec + P.length.toUInt64 + i.toUInt64) =
    UInt64.ofBitVec s0.core.pc.toBitVec + (P.length + i).toUInt64 by
      apply UInt64.toNat_inj.1; simp [UInt64.toNat_add]; omega, this]
  simp [List.getElem_append_right, List.getElem_append_left, hi]

/-- `Keep` along a run that keeps the code and every address of the data memory -/
theorem keep_of {s s' : X86KState} (hc : s'.code = s.code)
    (hd : ∀ a : BitVec 64, (s.core.data.dmem[a]?).isSome → (s'.core.data.dmem[a]?).isSome) :
    Keep (M := x86K) X86Executable X86Writable s s' :=
  ⟨fun a h => by simp only [X86Executable] at h ⊢; rw [hc]; exact h,
   fun a h => by simp only [X86Writable] at h ⊢; rw [hc]; exact ⟨hd _ h.1, h.2⟩⟩

theorem in_two {s s1 s2 : X86KState} {B : List UInt8} {n : Nat} (hB : BlockAt x86K X86Executable s B) (h1 : x86K.step s = some s1) (p : s1.core.pc = s.core.pc + Int64.ofNat n)
    (hn : n < B.length) (h2 : x86K.step s1 = some s2) : RunsIn x86K (x86K.observe s).programCounter.toNat B.length s s2 :=
  .step ⟨Nat.le_refl _, by omega⟩ h1 (.step (in_block hB.2.2.2 p hn) h2 .stop)

/-- the length of a block -/
macro "blen" : tactic => `(tactic| simp [bs, C.e103, C.e106, C.e107, C.e108, C.e109, C.e110, C.e111, C.e112, C.e113, C.e114, C.e116, C.e130, C.e132, C.e133, C.e135, bpush])

end X86K
