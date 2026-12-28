/- Bridge.Close.FullLpH (PROGCK-ALT-C): the `LpPartsH` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.FullAux
import Bridge.Close.FullSide
import Bridge.Close.FullIt
import Bridge.Close.StepB
import Bridge.Close.ItTab
import Bridge.Gen.ProgAll
import Bridge.Close.AvoidShape

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.InferN (consts)

/-- the table `closeTab ph` without any set of record names answers prelude names as `closeTab []` does -/
theorem lpH_tab_good (ph : List (Name × Head)) (L : Name → Bool) (hL : ∀ n, L n = true → closeName n = true)
    {n : Name} (hn : goodN n = true) : tabOff (closeTab ph) L n = closeTab [] n := by
  simp only [goodN, Bool.and_eq_true, Bool.not_eq_true'] at hn
  have hc : L n = false := by
    cases h : L n
    · rfl
    · have := hL n h; rw [hn.1] at this; cases this
  rw [tabOff_ag _ _ n hc]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn.2
  show List.lookup n ((Gen.fragPre ++ deqHeads) ++ ph) = List.lookup n ((Gen.fragPre ++ deqHeads) ++ [])
  have h1 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := ph) (k := n)
  have h2 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := []) (k := n)
  rw [h1, h2, hv]; rfl

theorem lpH_tyOk (ph : List (Name × Head)) (L : Name → Bool) (hL : ∀ n, L n = true → closeName n = true)
    {Γ : List Expr} {k : Nat} {e S : Expr}
    (h : Engine.tyOk (closeTab []) Gen.fragEqs Γ k e S = true) (hg : ∀ n ∈ consts e, goodN n = true) :
    Engine.tyOk (tabOff (closeTab ph) L) Gen.fragEqs Γ k e S = true :=
  Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) h fun n hn => lpH_tab_good ph L hL (hg n hn)

theorem lpH_deqB (ph : List (Name × Head)) (L : Name → Bool) (hL : ∀ n, L n = true → closeName n = true)
    (K : Nat) (hK : 19 ≤ K) : deqB (tabOff (closeTab ph) L) Gen.fragEqs K = true := by
  have h0 : deqB (closeTab []) Gen.fragEqs 19 = true := by decide +kernel
  have hg : (deqThms.all fun t => (consts t.S ++ consts t.lhs ++ consts t.rhs).all goodN) = true := by
    decide +kernel
  simp only [deqB, List.all_eq_true, Bool.and_eq_true] at h0 hg ⊢
  intro t ht
  have h1 := h0 t ht
  have h2 := hg t ht
  simp only [List.mem_append] at h2
  exact ⟨⟨lpH_tyOk ph L hL (tyOk_mono h1.1.1 hK) fun n hn => h2 n (.inl (.inl hn)),
    lpH_tyOk ph L hL (tyOk_mono h1.1.2 hK) fun n hn => h2 n (.inl (.inr hn))⟩,
    lpH_tyOk ph L hL (tyOk_mono h1.2 hK) fun n hn => h2 n (.inr hn)⟩

theorem lpH_trS (ph : List (Name × Head)) (L : Name → Bool) (hL : ∀ n, L n = true → closeName n = true)
    (s : Sh) (K : Nat) (hK : 3 * pc s + 4 ≤ K) :
    Engine.tyOk (tabOff (closeTab ph) L) Gen.fragEqs [] K (trS s) (.sort L1) = true := by
  refine lpH_tyOk ph L hL ?_ (goodN_trS s)
  have h := shT_ok s
  simp only [Engine.tyOk, infer_trS s K hK]
  cases s <;> first | exact h | (simp only [Gen.InferN.sortOf] at h ⊢; exact h)

theorem lpH_prod (ph : List (Name × Head)) (L : Name → Bool) (hL : ∀ n, L n = true → closeName n = true) :
    (tabOff (closeTab ph) L (nm "Prod") == some GenIte.prodHead) = true := by
  have hg : goodN (nm "Prod") = true := by decide +kernel
  rw [lpH_tab_good ph L hL hg]
  exact (closeTab_prod []).1

theorem lpH_fuel : ∀ l : List Sh, ∃ K0, ∀ K, K0 ≤ K → ∀ s ∈ l, 3 * pc s + 4 ≤ K
  | [] => ⟨0, fun _ _ _ h => by simp at h⟩
  | s :: l => by
    obtain ⟨K0, h⟩ := lpH_fuel l
    refine ⟨max K0 (3 * pc s + 4), fun K hK t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) hK
    · exact h K (Nat.le_trans (Nat.le_max_left _ _) hK) t ht

/-- names at a renamed def have root `nanoProg` or `m` (also their `.eq`) -/
theorem lpH_isAt {a : String} (h : '.' ∉ a.toList) {j : Nat} {m : Name}
    (hm : IsAt (trName (Gen.renS a)) j m) : closeName m = true ∧ closeName (m.str "eq") = true := by
  obtain ⟨r, hr, hr'⟩ := root_ren h
  have hd : trName (Gen.renS a) ≠ .anonymous := by
    rw [Gen.trName_renS h]; split <;> exact Name.noConfusion
  have hroot : nameRoot m = some r := by
    unfold IsAt kname kbname at hm
    rcases hm with rfl | rfl | rfl <;>
      rw [nameRoot_str _ _ (Name.noConfusion), nameRoot_str _ _ hd, hr]
  refine ⟨closeName_root hroot hr', closeName_root ?_ hr'⟩
  have : m ≠ .anonymous := by
    unfold IsAt kname kbname at hm
    rcases hm with rfl | rfl | rfl <;> exact Name.noConfusion
  rw [nameRoot_str _ _ this, hroot]


theorem lpH_auxName {n k : Name} (h : auxNameOf? n = some k) : n = .str k "eq" := by
  unfold auxNameOf? at h
  split at h
  · rename_i p; split at h
    · cases h; rfl
    · cases h
  · cases h

theorem lpH_dot {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∃ a : String, e.1 = Gen.renS a ∧ '.' ∉ a.toList := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨_, hres⟩ := Bridge.Gen.ProgAll.emitXs_names hsrc
  have hn : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem hc.mem
  rw [Gen.renameProg_names] at hn
  obtain ⟨a, ha, hea⟩ := List.mem_map.1 hn
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
  exact ⟨e0.1, hea.symm, Bridge.Gen.ProgAll.nodot_of_reserved (hres e0 he0)⟩

theorem lpH_closeG {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∀ m, (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
      (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains m = true → closeName m = true := by
  intro m hm
  obtain ⟨a, hea, hdot⟩ := lpH_dot hc
  have hm' := List.contains_iff_mem.mp hm
  obtain ⟨r0, hr0, hr0'⟩ := root_ren hdot
  have hd : trName (Gen.renS a) ≠ .anonymous := by
    rw [Gen.trName_renS hdot]; split <;> exact Name.noConfusion
  have hL : gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
      (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG = trName e.1 ::
      (((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).flatten.map Ent.name ++
        [(trName e.1).str "zero", (trName e.1).str "succ"]) := by
    simp [RK.toG, gNames, Ent.name]
  rw [hL] at hm'
  rcases List.mem_cons.1 hm' with rfl | hm'
  · rw [hea]; exact closeName_root hr0 hr0'
  rcases List.mem_append.1 hm' with hm' | hm'
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨g, hg, hng⟩ := List.mem_flatten.1 hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    obtain ⟨t, ht, htr⟩ := List.mem_filterMap.1 hr
    have ht' := List.mem_reverse.1 ht
    obtain ⟨k, hk, -, hgn⟩ := thmRK_form htr
    have hkm : k ∈ AN (auxEqs (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s) :=
      List.mem_filterMap.2 ⟨t, ht', hk⟩
    obtain ⟨j, -, -, hj⟩ := (auxNames_spec _ _ _ _ _ _).2 k hkm
    rw [hea] at hj
    have hnm : n.name ∈ gNames r.toG := by
      simp only [gNames]; exact List.mem_map.2 ⟨_, hng, rfl⟩
    rw [hgn] at hnm
    have hkn := lpH_isAt hdot hj
    rcases List.mem_cons.1 hnm with h1 | hnm
    · rw [h1]; exact hkn.1
    · rcases List.mem_cons.1 hnm with h2 | hnm
      · have := lpH_auxName hk
        rw [h2, this]; exact hkn.2
      · cases hnm
  · rcases List.mem_cons.1 hm' with rfl | hm'
    · rw [hea]; exact closeName_root (by rw [nameRoot_str _ _ hd, hr0]) hr0'
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · rw [hea]; exact closeName_root (by rw [nameRoot_str _ _ hd, hr0]) hr0'
      · cases hm'

theorem lpPartsH_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsH (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  have hG := lpH_closeG hc
  have hF : ∀ n, (fun _ : Name => false) n = true → closeName n = true := fun n h => by cases h
  obtain ⟨K1, hK1⟩ := lpH_fuel (res :: restOf ps fi)
  refine ⟨max 19 K1, fun K hK => ?_⟩
  have h13 : 19 ≤ K := Nat.le_trans (Nat.le_max_left _ _) hK
  have hK' : K1 ≤ K := Nat.le_trans (Nat.le_max_right _ _) hK
  have hf := hK1 K hK'
  have hT : ∀ (L : Name → Bool), (∀ n, L n = true → closeName n = true) → ∀ s' ∈ res :: restOf ps fi,
      Engine.tyOk (tabOff (closeTab (Gen.progHeadsF kf (renameProg o))) L) Gen.fragEqs [] K (trS s') (.sort L1) = true :=
    fun L hL s' hs' => lpH_trS _ L hL s' K (hf s' hs')
  have e0 : ∀ (L : Name → Bool), tabOff (closeTab (Gen.progHeadsF kf (renameProg o))) (fun _ => false) = lpT o kf := by
    intro L; funext n; simp [tabOff, lpT]
  refine ⟨lpH_prod _ _ hG, ?_, ?_, lpH_deqB _ _ hG K h13, ?_, ?_, ?_, ?_⟩
  · exact List.all_eq_true.2 fun s' hs' => hT _ hG s' (List.mem_cons_of_mem _ hs')
  · exact hT _ hG res List.mem_cons_self
  · have := lpH_prod (Gen.progHeadsF kf (renameProg o)) (fun _ => false) hF
    rw [e0 (fun _ => false)] at this; exact this
  · have := lpH_deqB (Gen.progHeadsF kf (renameProg o)) (fun _ => false) hF K h13
    rw [e0 (fun _ => false)] at this; exact this
  · refine List.all_eq_true.2 fun s' hs' => ?_
    have := hT (fun _ => false) hF s' (List.mem_cons_of_mem _ hs')
    rw [e0 (fun _ => false)] at this; exact this
  · have := hT (fun _ => false) hF res List.mem_cons_self
    rw [e0 (fun _ => false)] at this; exact this

end Bridge.Close
