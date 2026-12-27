/- Bridge.Close.FullLpAll (PROGCK-ALT-C): `LpParts` of a loop def from the conjunct groups, given the loop arms'
remaining side facts. -/
import Bridge.Close.FullLpN
import Bridge.Close.FullLpS
import Bridge.Close.FullLpH
import Bridge.Close.FullLpC
import Bridge.Close.FullLpA
import Bridge.Close.FullLpK2
import Bridge.Close.FullLpOk

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- **`LpParts` of a loop def** from its context and the arms' side facts:
`selfOk` of the succ body (GEN-FACTS), `annOk` / `DdAll` / `AuxIte` of the arms, the zero arm's aux records in the
table (`haux`) and read-set off the group (`hz`), the succ arm's records' full-table `kindB` (`hkS`) and heads
(`hdBs`) -/
theorem lpParts_ctx {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hself : selfOk e.1 (Gen.placeOf ps fi) s 0 = true)
    (haz : Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true)
    (hddz : NokC.DdAll z) (hdds : NokC.DdAll s)
    (hite : AuxIte (sigOf (renameProg o)) kf (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s)
    (haux : auxInB (lpT o kf) (groupsOf kf (renameProg o))
      (auxRecs (sigOf (renameProg o)) kf (trName e.1) (loopZPos ls Mo fi) (mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).reverse z) = true)
    (hz : ∀ n, RDn (trName e.1) (loopZPos ls Mo fi) z n →
      (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains n = false)
    (hkS : ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
      kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true)
    (hdBs : ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).all (fun g => g.all (hdB (lpT o kf))) = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpParts (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  have hT := lpPartsT_full hc haz has hddz hdds hite
  obtain ⟨a, hN⟩ := lpPartsN_full hc
  obtain ⟨b, hS⟩ := lpPartsS_full hc
  obtain ⟨c, hH⟩ := lpPartsH_full hc
  obtain ⟨d, hC⟩ := Bridge.Close.lpPartsC_of_selfOk hc hself
  obtain ⟨f, hT'⟩ := hT
  obtain ⟨g, hA⟩ := lpPartsA_full hc ⟨f, hT'⟩ haux hz
  obtain ⟨i, hK⟩ := lpPartsK_full hc hkS hdBs (lpCtx_sA hc) (lpCtx_cl hc)
  refine ⟨a + b + c + d + f + g + i, fun K hK0 => lpParts_of_groups (hN K (by omega)) (hS K (by omega))
    (hH K (by omega)) (hC K (by omega)) (hT' K (by omega)) (hA K (by omega)) (hK K (by omega))⟩

end Bridge.Close
