/- Bridge.Close.ProgCkEmit (INTEGRATOR): the conjuncts of `ProgCkN` that hold for EVERY `emitXs`-accepted program,
discharged by their ∀-program lemmas. What remains is the Bool `ProgCkE`.

* builtins conjunct: EXPR-1's `ProgAll.emitXs_renDom`;
* `(recNames R).Nodup`: ALT-B's `recNames_emitXs` (Close/RecNodup.lean);
* `shapeB`: GEN-FACTS' `ShapeB.emitXs_shapeB_ren`;
* `sigFlatB`: GEN-FACTS' `RenProg.emitXs_ren_prog` (it does not depend on `kf`). -/
import Bridge.Close.ProgCkSplit
import Bridge.Close.RecNodup
import Bridge.Gen.ShapeB
import Bridge.Gen.RenProg
import Bridge.Gen.ProgAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- what is left of `ProgCkN` for an `emitXs`-accepted program: `allSuf`, `fragThms` ok, `progOkB`, `kbOkB`,
on the renamed program -/
def ProgCkE (K kf : Nat) (o : List (String × X × X)) : Bool :=
  allSuf (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
    (groupsOf kf (renameProg o)) (genClose kf (renameProg o)) &&
  (Gen.fragThms kf (renameProg o)).all
    (fun t => t.ok (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K) &&
  Gen.progOkB kf (renameProg o) &&
  Gen.kbOkB (closeTab (Gen.progHeadsF kf (renameProg o))) (Gen.fragThms kf (renameProg o))

/-- **`ProgCkN` of an accepted program from `ProgCkE`** -/
theorem progCkN_of_emit {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {K kf : Nat}
    (hE : ProgCkE K kf o = true) : ProgCkN K kf o = true := by
  simp only [ProgCkE, Bool.and_eq_true] at hE
  obtain ⟨⟨⟨hall, h3⟩, h4⟩, h6⟩ := hE
  obtain ⟨-, -, h5⟩ := Gen.RenProg.emitXs_ren_prog h
  simp only [ProgCkN, ProgCk0, Bool.and_eq_true]
  exact ⟨Gen.ProgAll.emitXs_renDom h,
    ⟨⟨⟨⟨⟨⟨decide_eq_true (recNames_emitXs h kf).2, hall⟩, Gen.ShapeB.emitXs_shapeB_ren h⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩

end Bridge.Close
