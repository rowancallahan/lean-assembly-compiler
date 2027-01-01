-- SPDX-License-Identifier: GPL-2.0-only
import h_l10
import h_s10
import h_t10
import h_y16
import h_u10
import h_o41
import h_e70
import h_e72
import h_e124
import Same
/-! `Programs.made` for one text: nano's compiler for x86-64, as the Lean function, gives for the bytes of `$TEXT` exactly the bytes of the file `$CODE` (that nano's build writes). `env` gives the two file names. -/
namespace Made
set_option autoImplicit false
open Proven.Top Proven.Top.Alloc X86K NanoMain ParSpec
theorem y16 : C.y16 tt = ps := by
  rw [show C.y16 tt = C.v99 (CS.abs (CS.ofList tt)) 1 by rw [CS.abs_ofList]; rfl, CS.v99_abs]; exact h_y16
theorem words : C.e124 es = ws := by
  rw [show C.e124 es = CS.abs (CS.e124 (CS.ofList es)) by rw [← CS.e124_abs, CS.abs_ofList]]; exact h_e124
def code : List UInt8 := bs ws
theorem gen : genNanoX86 src = code := by
  unfold genNanoX86
  rw [ite_eq_left h_l10, h_s10, h_t10, y16, h_u10, h_o41]
  unfold C.e126
  simp only [h_e70, h_e72, Bool.false_eq_true, ite_false, words]
  have len : ws.length < 2 ^ 63 := by decide +kernel
  have small : ws.length ≤ 1073741824 := by decide +kernel
  have out := e131_gen src ws (by omega) 1073741824 0 [] (by omega) (by omega)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at out
  rw [out, List.nil_append, List.drop_zero]; rfl
/-- `Programs.made` (code/Calls86.lean) for this text: the compiler accepts it, and its code is these bytes -/
theorem made : compileNanoX86 (SrcC.mk src) = some ⟨code, 1, fun inp => [.alloc (spaceC src inp)]⟩ := by
  have ne : code ≠ [] := by decide +kernel
  have short : src.length ≤ 2 ^ 20 := by decide +kernel
  unfold compileNanoX86 compileGen; rw [show genNanoX86 (SrcC.mk src).text = code from gen]
  exact ite_eq_left ⟨ne, short⟩
end Made
