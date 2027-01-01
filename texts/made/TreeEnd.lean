-- SPDX-License-Identifier: GPL-2.0-only
import t_ser
import t_ok
import t_e70
import t_e72
import t_e124
import FromTree
import Nano.Expr.EvSem
import Same
/-! For the text in `$TEXT` and the code in `$CODE`: `Made.made`, the new `Programs.made` (texts/made/FromTree.lean), and `Made.outcome`, what every run of these bytes on Kraken does. -/
set_option autoImplicit false
namespace Made
open Proven.Top Proven.Top.Alloc X86K NanoMain ParSpec ExprSpec
def code : List UInt8 := bs ws
theorem x86_words : C.e124 es = ws := by
  rw [show C.e124 es = CS.abs (CS.e124 (CS.ofList es)) by rw [← CS.e124_abs, CS.abs_ofList]]; exact t_e124
theorem translated : treeCode (serialize bodies) = code := by
  unfold treeCode C.e126
  simp only [t_ser, t_e70, t_e72, Bool.false_eq_true, ite_false, x86_words]
  have len : ws.length < 2 ^ 63 := by decide +kernel
  have small : ws.length ≤ 1073741824 := by decide +kernel
  have out := e131_gen [] ws (by omega) 1073741824 0 [] (by omega) (by omega)
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at out
  rw [out, List.nil_append, List.drop_zero]; rfl
noncomputable def program : CompiledA := ⟨code, 1, fun inp => [.alloc (spaceC src inp)]⟩
/-- the new `Programs.made` for this program -/
theorem made : MadeTree src program := by
  have ne : code ≠ [] := by decide +kernel
  refine ⟨bodies, tree, ⟨ks, t_ok.1, t_ok.2⟩, by rw [translated]; exact ne, ?_⟩
  unfold program; rw [translated]
/-- **every correctly started run of these bytes**: too little work memory: status −1; else it ends with what the text says (`Txt.m`, the text as Lean reads it), if that fits the output block, or it stops with status −2 at a list limit -/
theorem outcome (input : List UInt8) (start : x86K.State) (call : Call) (started : StartCorrect x86K start call code input)
    (loaded : LoaderMaps X86Executable X86Writable start call code) :
    (call.workLength < memoryNeeded program input → ∃ finish, StopsWith x86K oomFlag start call finish) ∧
    (memoryNeeded program input ≤ call.workLength → (Txt.m input).length ≤ call.outputLength →
      (∃ finish, EndsWith x86K start call (Txt.m input) finish) ∨ ∃ finish, StopsWith x86K capStatus start call finish) := by
  obtain ⟨low, high⟩ := C_outcome_tree src program input start call ⟨made, started, loaded⟩
  refine ⟨low, fun room fits => ?_⟩
  obtain ⟨capped, done⟩ := high room bodies tree
  obtain ⟨p, ds, st, dm, hp, he, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice reads
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt started.inputSmall (by decide)
  have eqp : p = bodies := Option.some.inj (hp.symm.trans tree)
  rcases ev_sem (κ := κC) hp he hnd hn hm hmn hmp hmr hin (by decide) (Txt.nano.computes input) with h | h <;> rw [eqp] at h
  · exact .inl ((done _ h).2 fits)
  · exact .inr (capped h)
end Made
