/- Bridge.Close.FullLpN (PROGCK-ALT-C): the `LpPartsN` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.FullSide
import Bridge.Close.FullAux
import Bridge.Gen.RenProg
import Bridge.Gen.MainSig
import Bridge.Gen.DefTab

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem nsz_isAt {d : Name} {j : Nat} {m : Name} (h : IsAt d j m) : ndep m = ndep d + 2 := by
  unfold IsAt kname kbname at h
  rcases h with rfl | rfl | rfl <;> simp [ndep]

theorem thmRK_one (t : Thm) (k : Name) (hk : auxNameOf? t.n = some k) :
    ∃ r, thmRK t = some r ∧ r.toG.map Ent.name = [k, k.str "eq"] := by
  have hn : t.n = k.str "eq" := by
    unfold auxNameOf? at hk
    split at hk
    · rename_i p hp
      split at hk
      · cases hk; exact hp
      · cases hk
    · cases hk
  unfold thmRK Gen.auxName?
  rw [hk]
  dsimp only
  split
  · exact ⟨_, rfl, by simp [RK.toG, Ent.name, hn]⟩
  · exact ⟨_, rfl, by simp [RK.toG, Ent.name, hn]⟩

theorem thmRK_none (t : Thm) (hk : auxNameOf? t.n = none) : thmRK t = none := by
  unfold thmRK Gen.auxName?; rw [hk]

theorem thmRK_namesN (L : List Thm) :
    ((L.filterMap thmRK).map RK.toG).flatten.map Ent.name = (AN L).flatMap (fun k => [k, k.str "eq"]) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    cases hk : auxNameOf? t.n with
    | none =>
      simp only [List.filterMap_cons, thmRK_none t hk, AN, hk]
      simpa [AN] using ih
    | some k =>
      obtain ⟨r, hr, hn⟩ := thmRK_one t k hk
      simp only [List.filterMap_cons, hr, AN, hk, List.map_cons, List.flatten_cons, List.map_append,
        List.flatMap_cons, hn]
      simp only [AN] at ih
      rw [ih]

theorem nsz_str (n : Name) (s : String) : ndep (n.str s) = ndep n + 1 := rfl

theorem mem_pairs {T : Name} {ks : List Name} (hk : ∀ k ∈ ks, ∃ j, IsAt T j k) {x : Name}
    (hx : x ∈ ks.flatMap fun k => [k, k.str "eq"]) : ndep x = ndep T + 2 ∨ ndep x = ndep T + 3 := by
  obtain ⟨k, hk1, hk2⟩ := List.mem_flatMap.1 hx
  obtain ⟨j, hj⟩ := hk k hk1
  have := nsz_isAt hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
  rcases hk2 with rfl | rfl
  · exact Or.inl this
  · exact Or.inr (by rw [nsz_str]; omega)

theorem nodup_pairs (T : Name) : ∀ ks : List Name, ks.Nodup → (∀ k ∈ ks, ∃ j, IsAt T j k) →
    (ks.flatMap fun k => [k, k.str "eq"]).Nodup
  | [], _, _ => List.nodup_nil
  | k :: ks, hn, hk => by
    have hn' := List.nodup_cons.1 hn
    have ih := nodup_pairs T ks hn'.2 (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    obtain ⟨j, hj⟩ := hk k (List.mem_cons_self ..)
    have hk0 := nsz_isAt hj
    rw [List.flatMap_cons]
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ih⟩
    · intro h; have := congrArg ndep h; rw [nsz_str] at this; omega
    · intro hm
      obtain ⟨k', hk', hk''⟩ := List.mem_flatMap.1 hm
      obtain ⟨j', hj'⟩ := hk k' (List.mem_cons_of_mem _ hk')
      have hk1 := nsz_isAt hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk''
      rcases hk'' with h | h
      · exact hn'.1 (h ▸ hk')
      · have := congrArg ndep h; rw [nsz_str] at this; omega
    · intro hm
      obtain ⟨k', hk', hk''⟩ := List.mem_flatMap.1 hm
      obtain ⟨j', hj'⟩ := hk k' (List.mem_cons_of_mem _ hk')
      have hk1 := nsz_isAt hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk''
      rcases hk'' with h | h
      · have := congrArg ndep h; rw [nsz_str] at this; omega
      · have h2 : k = k' := by injection h
        exact hn'.1 (h2 ▸ hk')

theorem lp_nodup (T : Name) (ks : List Name) (hn : ks.Nodup) (hk : ∀ k ∈ ks, ∃ j, IsAt T j k) :
    (T :: ((ks.flatMap fun k => [k, k.str "eq"]) ++ [T.str "zero", T.str "succ"])).Nodup := by
  have hp := nodup_pairs T ks hn hk
  have hz : (T.str "zero" ≠ T.str "succ") := by intro h; injection h with _ h; exact absurd h (by decide)
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hm; have := mem_pairs hk hm; omega
  · intro h; have := congrArg ndep h; rw [nsz_str] at this; omega
  · intro h; have := congrArg ndep h; rw [nsz_str] at this; omega
  · refine List.nodup_append.2 ⟨hp, ?_, ?_⟩
    · simp
    · intro x hx y hy hxy
      subst hxy
      have := mem_pairs hk hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> (rw [nsz_str] at this; omega)

/-- the shape of a renamed def's name -/
def tform (T : Name) : Prop := T = .str .anonymous "m" ∨ ∃ x, T = .str (.str .anonymous "nanoProg") x

theorem tform_prog {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, tform (trName e.1) := by
  intro e he
  have hn : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem he
  rw [Gen.renameProg_names] at hn
  obtain ⟨a, ha, hea⟩ := List.mem_map.1 hn
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
  rw [← hea, Gen.trName_renS (hdot e0 he0)]
  split
  · exact Or.inl (by rename_i h; rw [h])
  · exact Or.inr ⟨_, rfl⟩

theorem isAt_shape {d : Name} {j : Nat} {m : Name} (h : IsAt d j m) : ∃ s x, m = .str (.str d s) x := by
  unfold IsAt kname kbname at h
  rcases h with rfl | rfl | rfl
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- an aux name of one def is none of another def's name / `.zero` / `.succ` -/
theorem isAt_ne {T T' : Name} (hT : tform T) (hT' : tform T') {j : Nat} {m : Name} (h : IsAt T' j m) :
    m ≠ T ∧ m ≠ T.str "zero" ∧ m ≠ T.str "succ" := by
  obtain ⟨s, x, rfl⟩ := isAt_shape h
  rcases hT with rfl | ⟨y, rfl⟩ <;> rcases hT' with rfl | ⟨y', rfl⟩ <;> simp [Name.str.injEq]

theorem str_ne {T T' : Name} (hT : tform T) (hT' : tform T') (s : String) : T'.str s ≠ T := by
  rintro rfl
  rcases hT with h | ⟨y, h⟩ <;> rcases hT' with h' | ⟨y', h'⟩ <;> simp_all

theorem auxKey_isAt {kf : Nat} {o' : List (String × X × X)} (hA : ∀ e ∈ o', isAuxName (trName e.1) = false) :
    ∀ p ∈ (allEqs kf o').filterMap Gen.auxHead, ∃ e'' ∈ o', ∃ j, IsAt (trName e''.1) j p.1 := by
  intro p hp
  obtain ⟨t, ht, hp'⟩ := List.mem_filterMap.1 hp
  obtain ⟨n, h⟩ := p
  have hn := Gen.auxHead_name hp'
  unfold allEqs at ht
  obtain ⟨e'', he'', ht'⟩ := List.mem_flatMap.1 ht
  have hm : n ∈ AN (defEqs (sigOf o') kf e'') := List.mem_filterMap.2 ⟨t, ht', hn⟩
  obtain ⟨j, hj⟩ := (defNames_spec' (sigOf o') kf e'' (hA e'' he'')).2 n hm
  exact ⟨e'', he'', j, hj⟩

theorem pre_close' : (Gen.fragPre ++ deqHeads).all (fun p => !closeName p.1 || p.1 == nm "m") = true := by
  decide +kernel

theorem lpT_none {o : List (String × X × X)} {kf : Nat} (hA : ∀ e ∈ renameProg o, isAuxName (trName e.1) = false)
    {n : Name} (hn : closeName n = true) (hm : n ≠ nm "m")
    (h1 : ∀ e' ∈ renameProg o, n ≠ trName e'.1) (h2 : ∀ e' ∈ renameProg o, ∀ j, ¬ IsAt (trName e'.1) j n) :
    lpT o kf n = none := by
  show (Gen.fragPre ++ deqHeads ++ Gen.progHeadsF kf (renameProg o)).lookup n = none
  refine Gen.lookup_none_of fun p hp e => ?_
  subst e
  rcases List.mem_append.1 hp with hp | hp
  · have := List.all_eq_true.1 pre_close' p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this with h | h
    · rw [hn] at h; cases h
    · exact hm h
  · unfold Gen.progHeadsF at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨e', he', hq⟩ := List.mem_filterMap.1 hp
      obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact h1 e' he' rfl
    · obtain ⟨e'', he'', j, hj⟩ := auxKey_isAt hA p hp
      exact h2 e'' he'' j hj

theorem headSc_def (qs : List Sh) (r : Sh) : headSc ⟨[], qs.map trS, trS r⟩ = true := by
  unfold headSc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.length_map]
  refine ⟨fun i hi => ?_, ?_⟩
  · have : ((qs.map trS).getD i (.bvar 0)) = trS (qs[i]'hi) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    show sc i ((qs.map trS).getD i (.bvar 0)) = true
    rw [this]
    exact Engine.sc_mono (Nat.zero_le i) (GenNorm.sc_trS _)
  · exact Engine.sc_mono (Nat.zero_le _) (GenNorm.sc_trS _)

theorem lpPartsN_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsN (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  refine ⟨0, fun K _ => ?_⟩
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names hsrc
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hNO := namesOk_renameProg hnd hdot
  obtain ⟨hnd', hinj, hAux, hpre⟩ := hNO.parts
  have hf := tform_prog hdot
  have hmem := hc.mem
  have hTf := hf e hmem
  have hmem' := hmem
  unfold renameProg at hmem'
  obtain ⟨a, ha, hea⟩ := List.mem_map.1 hmem'
  have han : a.1 ∈ o.map (·.1) := List.mem_map_of_mem ha
  have he1 : e.1 = Gen.renS a.1 := by rw [← hea]; exact Gen.renN_renS han
  have hanon : trName e.1 ≠ .anonymous := by
    rcases hTf with h | ⟨x, h⟩ <;> rw [h] <;> exact Name.noConfusion
  have hcl : closeName (trName e.1) = true := by
    obtain ⟨r, hr, hr'⟩ := root_ren (hdot a ha)
    rw [he1]; exact closeName_root hr hr'
  have hclz : ∀ s, closeName ((trName e.1).str s) = true := fun s => by
    obtain ⟨r, hr, hr'⟩ := root_ren (hdot a ha)
    rw [he1]; exact closeName_root (r := r) (by rw [nameRoot_str _ _ (he1 ▸ hanon)]; exact hr) hr'
  have hmF : nm "m" = Name.str .anonymous "m" := rfl
  have hnone : ∀ s, (s = "zero" ∨ s = "succ") → (lpT o kf ((trName e.1).str s) == none) = true := fun s hs => by
    have := lpT_none (kf := kf) hAux (hclz s) (by rw [hmF]; exact str_ne (Or.inl rfl) hTf s)
      (fun e' he' => str_ne (hf e' he') hTf s)
      (fun e'' he'' j hj => by
        have := isAt_ne hTf (hf e'' he'') hj
        rcases hs with rfl | rfl
        · exact this.2.1 rfl
        · exact this.2.2 rfl)
    rw [this]; rfl
  have hmain := Gen.MainSig.emitXs_main hsrc
  have hhead : (match lpT o kf (trName e.1) with
      | some h => h.ps.isEmpty && piV h.Ts h.B == piV ((mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).map trS) (trS res) && headSc h
      | none => true) = true := by
    by_cases hm : a.1 = "m"
    · exfalso
      have hmo : ("m", a.2) ∈ o := by rw [← hm]; exact ha
      have hl : o.lookup "m" = some a.2 := GenNorm.lookup_of_nodup hnd hmo
      have hs : sigTy a.2.1 = some ([.ls], .ls) := by
        unfold sigOf at hmain; rw [hl] at hmain; exact hmain
      have hD : ∀ n ∈ renDom o, reserved n = false := fun n hn => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
        exact hres e' he'
      have h1 := Gen.RenProg.sigTy_ren hD _ _ hs
      have h2 : e.2.1 = renX (renDom o) a.2.1 := by rw [← hea]
      have := hc.sig
      rw [h2, h1] at this
      cases this
      have := hc.shape.2
      simp at this
    · have hTa : trName e.1 = .str (.str .anonymous "nanoProg") a.1 := by
        rw [he1, Gen.trName_renS (hdot a ha), ite_eq_right_iff.2 (fun h => absurd h hm)]
      have hpre : (Gen.fragPre ++ deqHeads).lookup (trName e.1) = none := by
        refine Gen.lookup_none_of fun p hp e' => ?_
        have := List.all_eq_true.1 pre_close' p hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
        rcases this with h | h
        · rw [e', hcl] at h; cases h
        · rw [e', hTa, hmF] at h; simp at h
      have htn : ((renameProg o).map fun e => trName e.1).Nodup := by
        have : ((renameProg o).map fun e => trName e.1) = ((renameProg o).map (·.1)).map trName := by
          simp [List.map_map, Function.comp_def]
        rw [this]
        refine List.pairwise_map.2 (hnd'.imp_of_mem fun {x y} hx hy hxy h => hxy ?_)
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 hx
        obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 hy
        exact hinj e1 he1 e2 he2 h
      have hL : lpT o kf (trName e.1) = some ⟨[], ps.map trS, trS res⟩ := by
        show (Gen.fragPre ++ deqHeads ++ Gen.progHeadsF kf (renameProg o)).lookup (trName e.1) = _
        rw [Gen.lookup_append_none _ hpre]
        unfold Gen.progHeadsF
        refine Gen.lookup_append_some _ (GenNorm.lookup_of_nodup ?_ ?_)
        · exact (Gen.defKeys_sub (renameProg o)).nodup htn
        · exact List.mem_filterMap.2 ⟨e, hmem, by simp [hc.sig]⟩
      have hps : Sh.nt :: ps.tail = ps := by
        have := hc.shape.2
        cases ps with
        | nil => simp at this
        | cons p tl => simp at this; simp [this]
      rw [hL]
      simp only [hps]
      simp [headSc_def]
  have hnodup : decide (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
      (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).Nodup = true := by
    apply decide_eq_true
    have hsp := auxNames_spec (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s
    have hnm : gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG =
        trName e.1 :: (((AN (auxEqs (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0)
          (.nt :: ps.reverse) s)).reverse.flatMap fun k => [k, k.str "eq"]) ++
          [(trName e.1).str "zero", (trName e.1).str "succ"]) := by
      unfold lpSAux
      simp only [RK.toG, gNames, List.map_cons, List.map_append, Ent.name, List.map_flatten]
      have h := thmRK_namesN (auxEqs (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0)
        (.nt :: ps.reverse) s).reverse
      have hr : AN (auxEqs (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0)
        (.nt :: ps.reverse) s).reverse = (AN (auxEqs (sigOf (renameProg o)) kf (trName e.1)
          (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s)).reverse := List.filterMap_reverse
      rw [hr] at h
      simp only [List.map_flatten, List.map_map] at h ⊢
      rw [h]; rfl
    rw [hnm]
    refine lp_nodup _ _ (List.pairwise_reverse.2 (hsp.1.imp fun h e => h e.symm)) fun k hk => ?_
    obtain ⟨j, -, -, hj⟩ := hsp.2 k (List.mem_reverse.1 hk)
    exact ⟨j, hj⟩
  have hz := hnone "zero" (Or.inl rfl)
  have hs' := hnone "succ" (Or.inr rfl)
  have hcn := closeName_ne hcl
  have hzn := closeName_ne (hclz "zero")
  have hsn := closeName_ne (hclz "succ")
  exact ⟨hcn.1, hcn.2, hzn.1, hzn.2, hsn.1, hsn.2, fragEqs_noCN hcl,
    List.all_eq_true.2 fun p hp => by
      simp only [Bool.and_eq_true]
      exact ⟨List.all_eq_true.1 (fragEqs_noCN (hclz "zero")) p hp, List.all_eq_true.1 (fragEqs_noCN (hclz "succ")) p hp⟩,
    hnodup, hz, hs', hhead⟩

end Bridge.Close
