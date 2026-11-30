/- Bridge.Close.FullLpOkGe (PROGCK-ALT-A): `lpOk_emitXs` with `progOkB` discharged (`emitXs_ren_prog_ge`): the loop
conjunct from the per-loop parts at all large `kf`. -/
import Bridge.Close.FullLpOk
import Bridge.Gen.ProgMono

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem lpOk_emitXs_ge {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hparts : ∃ kf1, ∀ kf, kf1 ≤ kf → ∀ e ps res ls Mo fi z T0 s, LoopCtx o kf e ps res ls Mo fi z T0 s →
      ∃ K0, ∀ K, K0 ≤ K → LpParts (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o))
        e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s)
        (.regular 1)) :
    Ev2 fun K kf => LpOk K kf (renameProg o) := by
  obtain ⟨a, ha⟩ := Gen.ProgMono.emitXs_ren_prog_ge h
  obtain ⟨b, hb⟩ := hparts
  exact lpOk_emitXs h ⟨max a b, fun kf hk => ⟨(ha kf (by omega)).1, hb kf (by omega)⟩⟩

end Bridge.Close
