/- Bridge.Gen.KProg: the PROGRAM-ONLY conjuncts of `GenOkF` (no export / stream records), as one Bool that the kernel
evaluates per program (`decide +kernel`; `o` from the source bytes by `emitXs`, which the kernel reduces). -/
import Bridge.Gen.Frag

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.GenNorm

/-- `GenOkF`'s conjuncts that read only the program: the `xsh`/body/name checks (`progOkB`), flat signatures
(`sigFlatB`), the `ite` branch heads (`kbOkB`) and the stored equations' typing (`Thm.ok` of `fragThms`) -/
def progOnlyB (K kf : Nat) (o : List (String × ExprSpec.X × ExprSpec.X)) : Bool :=
  progOkB kf o && GenMain.sigFlatB o && kbOkB (fragTab (progHeadsF kf o)) (fragThms kf o) &&
  (fragThms kf o).all (fun t => t.ok (fragTab (progHeadsF kf o)) fragEqs K)

theorem progOnlyB_parts {K kf : Nat} {o : List (String × ExprSpec.X × ExprSpec.X)} (h : progOnlyB K kf o = true) :
    progOkB kf o = true ∧ GenMain.sigFlatB o = true ∧ kbOkB (fragTab (progHeadsF kf o)) (fragThms kf o) = true ∧
      (fragThms kf o).all (fun t => t.ok (fragTab (progHeadsF kf o)) fragEqs K) = true := by
  simp only [progOnlyB, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Bridge.Gen
