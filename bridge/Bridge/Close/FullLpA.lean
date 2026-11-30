/- Bridge.Close.FullLpA (PROGCK-ALT-B): the `LpPartsA` conjuncts of a loop record's `lpB`: the zero arm's checks at
the group's table `A` (the table without the group's own names). They are the zero arm's checks at the full table
(`LpPartsT`, `auxInB` at `tab2`), restricted (`nok_ag`, `tyOk_ag`, `auxInB_ag`): what the zero arm reads (`N_cnsts`,
`nokTs_cnsts`, `auxRecs_keys`) avoids the group's names, as in `LoopAvoid.hloop_of`. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.LoopAvoid

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- **`LpPartsA` by restriction**: from the zero arm's checks at `tab2`, when its read-set avoids the group's names -/
theorem lpPartsA_of {tab2 : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint}
    (hnok : nok sig kf K tab2 eqs (trName nS) iz (Sh.nt :: rest).reverse z = true)
    (haux : auxInB tab2 L0 (auxRecs sig kf (trName nS) iz (Sh.nt :: rest).reverse z) = true)
    (hty : tyOk tab2 eqs (((Sh.nt :: rest).reverse).map trS) K (N (trName nS) iz (Sh.nt :: rest).reverse z) (trS res)
      = true)
    (hav : ∀ n, RDn (trName nS) iz z n → (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains n = false) :
    LpPartsA tab2 eqs K sig kf L0 nS rest res z s iz isu sAux hint := by
  have hag := tabOff_ag tab2 (fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m)
  refine ⟨?_, ?_, ?_⟩
  · rw [nok_ag hag sig kf K _ _ _ _ (fun e he => avoidC_of_cnsts fun n hn => hav n (nokTs_cnsts sig kf _ _ _ z e he n hn))]
    exact hnok
  · rw [auxInB_ag hag (fun p hp => hav _ (.inr (.inr (auxRecs_keys sig kf _ _ _ z p hp))))]
    exact haux
  · rw [tyOk_ag hag (avoidC_of_cnsts fun n hn => hav n (N_cnsts _ _ _ z n hn))]
    exact hty

/-- **the zero arm avoids the loop group's names**: its user constants are not aux-shaped and not `n`, `n.zero`,
`n.succ`; its aux names lie in `z`'s range, before the succ arm's; the fixed prelude names are not `closeName`s -/
theorem lpA_avoid (sig : String → Option (List Sh × Sh)) (kf : Nat) {nS : String} {rest : List Sh} {res : Sh}
    {z s : X} {iz isu : Nat} {Γs : List Sh} {hint : ReducibilityHint} (hpos : iz + size z ≤ isu)
    (hzA : avoidX auxLike z = true) (hzL : avoidX (lpL (trName nS)) z = true)
    (hcl : ∀ m ∈ gNames (RK.lp nS rest res z s iz isu ((auxEqs sig kf (trName nS) isu Γs s).reverse.filterMap thmRK)
      hint).toG, closeName m = true) :
    ∀ n, RDn (trName nS) iz z n →
      (gNames (RK.lp nS rest res z s iz isu ((auxEqs sig kf (trName nS) isu Γs s).reverse.filterMap thmRK)
        hint).toG).contains n = false := by
  intro m hm
  cases hc : (gNames (RK.lp nS rest res z s iz isu ((auxEqs sig kf (trName nS) isu Γs s).reverse.filterMap thmRK)
      hint).toG).contains m with
  | false => rfl
  | true =>
    exfalso
    have hm' := List.contains_iff_mem.mp hc
    have hmc := hcl m hm'
    have hgn : m = trName nS ∨ (∃ t' ∈ (auxEqs sig kf (trName nS) isu Γs s).reverse, ∃ k, auxNameOf? t'.n = some k ∧
        (m = k ∨ m = k.str "eq")) ∨ m = (trName nS).str "zero" ∨ m = (trName nS).str "succ" := by
      simp only [RK.toG, gNames, List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, Ent.name] at hm'
      rcases hm' with h0 | h0 | h0 | h0
      · exact .inl h0
      · rw [lp_flat_names] at h0; exact .inr (.inl (lp_thm_names _ m h0))
      · exact .inr (.inr (.inl h0))
      · exact .inr (.inr (.inr h0))
    rcases hm with hu | hf | ⟨j, hj1, hj2, hj⟩
    · obtain ⟨c, hcy, rfl⟩ := List.mem_map.mp hu
      have a1 := avoidX_xcs hzA c hcy
      have a2 := avoidX_xcs hzL c hcy
      simp only [lpL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at a2
      rcases hgn with h0 | ⟨t', -, k, hk, hk'⟩ | h0 | h0
      · exact a2.1.1 h0
      · have : auxLike (trName c) = true := by
          rcases hk' with h0 | h0
          · rw [h0]; simp [auxLike, (auxNameOf_some hk).2]
          · rw [h0]; simp [auxLike, auxNameOf?, (auxNameOf_some hk).2]
        rw [a1] at this; cases this
      · exact a2.1.2 h0
      · exact a2.2 h0
    · have := List.all_eq_true.mp fixedN_not_close m hf
      rw [hmc] at this; cases this
    · obtain ⟨X, rfl, hX⟩ := isAtForm hj
      rcases hgn with h0 | ⟨t', ht', k, hk, hk'⟩ | h0 | h0
      · exact strNe2 _ _ _ h0
      · obtain ⟨j', hj1', hj2', hj'⟩ := (auxNames_spec sig kf (trName nS) isu Γs s).2 k
          (List.mem_filterMap.mpr ⟨t', List.mem_reverse.mp ht', hk⟩)
        rcases hk' with h0 | h0
        · have := isAt_inj (h0 ▸ (show IsAt (trName nS) j (Name.str (Name.str (trName nS) X) (toString j)) by
            rcases hX with rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr (.inl rfl)
            · exact .inr (.inr rfl))) hj'
          omega
        · injection h0 with _ h0'; exact toString_ne_eq j h0'
      · injection h0 with h0'; exact strNe _ _ h0'
      · injection h0 with h0'; exact strNe _ _ h0'

/-- **`LpPartsA` for a loop record of an accepted program**, at the full table `lpT`, from the zero arm's
full-table checks (`nok`, `auxInB`, `tyOk`) and its body facts -/
theorem lpPartsA_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (_hc : LoopCtx o kf e ps res ls Mo fi z T0 s) {K : Nat}
    (hnok : nok (sigOf (renameProg o)) kf K (lpT o kf) Gen.fragEqs (trName e.1) (loopZPos ls Mo fi)
      (Sh.nt :: ps.tail).reverse z = true)
    (haux : auxInB (lpT o kf) (groupsOf kf (renameProg o))
      (auxRecs (sigOf (renameProg o)) kf (trName e.1) (loopZPos ls Mo fi) (Sh.nt :: ps.tail).reverse z) = true)
    (hty : tyOk (lpT o kf) Gen.fragEqs (((Sh.nt :: ps.tail).reverse).map trS) K
      (N (trName e.1) (loopZPos ls Mo fi) (Sh.nt :: ps.tail).reverse z) (trS res) = true)
    (hzA : avoidX auxLike z = true) (hzL : avoidX (lpL (trName e.1)) z = true)
    (hcl : ∀ m ∈ gNames (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
      (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG, closeName m = true) :
    LpPartsA (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) :=
  lpPartsA_of hnok haux hty
    (lpA_avoid (sigOf (renameProg o)) kf (by simp only [loopZPos, loopSPos, size]; omega) hzA hzL hcl)

end Bridge.Close
