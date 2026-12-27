/- Bridge.Close.FullLpAll2 (PROGCK-ALT-C): `LpParts` of a loop def with the arms' side facts discharged, except
`selfOk` of the succ body (GEN-FACTS), `annOk` of the arms, and the succ arm's records' full-table `kindB`. -/
import Bridge.Close.FullLpAll
import Bridge.Close.FullLpSzA
import Bridge.Close.FullLpSzX
import Bridge.Close.FullLpSdd
import Bridge.Close.FullLpSite
import Bridge.Close.FullLpShd
import Bridge.Close.FullLpSann

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem lpParts_ctx2 {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hself : selfOk e.1 (Gen.placeOf ps fi) s 0 = true)
    (haz : Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true)
    (hkS : ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
      kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpParts (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) :=
  lpParts_ctx hc hself haz has (lpCtx_dd hc).1 (lpCtx_dd hc).2 (lpCtx_ite hc)
    (lpCtx_hauxZ hc (lpCtx_iteZ hc)) (lpCtx_hz hc) hkS (lpCtx_hdBs hc)


/-- **FullOk's loop conjunct for every accepted program**, given: the program check at all large `kf` (`hprog`),
`selfOk` of each loop's succ body (`hself`, GEN-FACTS), and the succ arm's aux records' `kindB` at the full table
(`hkS`, the aux/cs kinds at the full table) -/
theorem lpOk_emitXs2 {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hprog : ∃ kf0, ∀ kf, kf0 ≤ kf → Gen.progOkB kf (renameProg o) = true)
    (hself : ∀ kf e ps res ls Mo fi z T0 s, LoopCtx o kf e ps res ls Mo fi z T0 s → selfOk e.1 (Gen.placeOf ps fi) s 0 = true)
    (hkS : ∀ kf e ps res ls Mo fi z T0 s, LoopCtx o kf e ps res ls Mo fi z T0 s →
      ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
        kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true) :
    Ev2 fun K kf => LpOk K kf (renameProg o) := by
  obtain ⟨a, ha⟩ := hprog
  obtain ⟨b, hb⟩ := lpCtx_ann ⟨src, h⟩
  refine lpOk_emitXs h ⟨max a b, fun kf hk => ⟨ha kf (by omega), fun e ps res ls Mo fi z T0 s hc => ?_⟩⟩
  obtain ⟨haz, has⟩ := hb kf (by omega) hc
  exact lpParts_ctx2 hc (hself kf e ps res ls Mo fi z T0 s hc) haz has (hkS kf e ps res ls Mo fi z T0 s hc)

end Bridge.Close
