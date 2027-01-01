/- Small facts between the Sail RV64 model and the top-level statement (`Spec/Top.lean`), namespace `Proven.Top`.

`wordBytes` (little-endian bytes of instruction words), `mapM_some`, `register_of`, `isSome_of_cfg` (a configured
state has its registers present), `step_of_retires` (`Retires s t` gives `riscv.step s = some t`).  The adapter
`implements1_top` from `Implements1With` that was here is not in the tree (Testing/notes/ARCHIVE.md, compiler #1). -/
import Spec.RiscvMachine
import Spec.Implements1
import Spec.Riscv
import Nano.Base.Riscv.Steps.Step
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Proven.Top

/-- the little-endian bytes of the instruction words -/
def wordBytes (code : List (BitVec 32)) : List UInt8 :=
  code.flatMap fun w =>
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8].map UInt8.ofBitVec


theorem mapM_some (g : Nat → Option UInt8) :
    ∀ (offsets : List Nat) (bytes : List UInt8), offsets.mapM g = some bytes ↔ offsets.map g = bytes.map some
  | [], [] => by simp
  | [], _ :: _ => by simp
  | offset :: offsets, bytes => by
    rw [List.mapM_cons]
    cases hg : g offset with
    | none => cases bytes <;> simp [hg]
    | some byte =>
      cases bytes with
      | nil => cases hm : offsets.mapM g <;> simp_all
      | cons first rest =>
        have := mapM_some g offsets rest
        cases hm : offsets.mapM g <;> simp_all


theorem register_of {value : Option (BitVec 64)} {target : UInt64} (hsome : value.isSome)
    (h : (value.map UInt64.ofBitVec).getD 0 = target) : value = some (BitVec.ofNat 64 target.toNat) := by
  cases value with
  | none => simp at hsome
  | some v => subst h; simp

theorem isSome_of_cfg {F : BitVec 64 → Prop} {state : St} (configured : CfgFor F state) {register : Register}
    (hregister : register ∈ [Register.mideleg, .mip, .mie, .sig_meip, .sig_seip, .pmpaddr_n, .minstret, .PC,
      .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
      .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]) :
    (state.regs.get? register).isSome := by
  rw [Std.ExtDHashMap.isSome_get?_eq_contains]; exact configured.present _ hregister

theorem step_of_retires {state next : St} (h : Retires state next) : riscv.step state = some next := by
  obtain ⟨⟨_, _, hrun⟩, htry⟩ := h
  show riscvStep state = some next
  unfold riscvStep; rw [hrun, htry]




end Proven.Top
