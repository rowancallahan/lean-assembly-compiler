/- Bridge.Close.FullLpA (PROGCK-ALT-C): the `LpPartsA` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpT
import Bridge.Close.Prefix

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- **the restriction step**: the three zero-arm facts at the full table `tab2` give `LpPartsA` (the table `A`), as soon
as the loop group's names (`L`) miss the zero arm's read-set (`hz`) and the fixed prelude names (`hfix`) -/
theorem lpPartsA_of_tab2 {tab2 : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {L0 : List (List Ent)} {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint}
    (hz : ∀ n, RDn (trName nS) iz z n →
      (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains n = false)
    (hnok : nok sig kf K tab2 eqs (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z = true)
    (haux : auxInB tab2 L0 (auxRecs sig kf (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true)
    (hty : Engine.tyOk tab2 eqs (((mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z)
      (trS res) = true) :
    LpPartsA tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint := by
  have hag := tabOff_ag tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m
  have hN : avoidC (fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m)
      (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true :=
    avoidC_of_cnsts fun n h => hz n (N_cnsts _ _ _ z n h)
  exact {
    aNokZ := by
      rw [nok_ag hag sig kf K _ _ _ _ (fun e he => avoidC_of_cnsts fun n h => hz n (nokTs_cnsts sig kf _ _ _ z e he n h))]
      exact hnok
    aAuxZ := by
      rw [auxInB_ag hag (fun p hp => hz _ (.inr (.inr (auxRecs_keys sig kf _ _ _ z p hp))))]
      exact haux
    aTyZ := by rw [tyOk_ag hag hN]; exact hty }

/-- **`LpPartsA`** at all large `K`, from the zero arm's full-table facts (`hT`'s `nokZ2` / `tyZ2`), its aux records
in the table (`haux`), and its read-set missing the group's names (`hz`) -/
theorem lpPartsA_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (_hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hT : ∃ K0, ∀ K, K0 ≤ K → LpPartsT (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o))
      e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1))
    (haux : auxInB (lpT o kf) (groupsOf kf (renameProg o))
      (auxRecs (sigOf (renameProg o)) kf (trName e.1) (loopZPos ls Mo fi) (mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).reverse z) = true)
    (hz : ∀ n, RDn (trName e.1) (loopZPos ls Mo fi) z n →
      (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains n = false) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsA (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨K0, hK⟩ := hT
  exact ⟨K0, fun K hK0 => lpPartsA_of_tab2 hz (hK K hK0).nokZ2 haux (hK K hK0).tyZ2⟩

end Bridge.Close
