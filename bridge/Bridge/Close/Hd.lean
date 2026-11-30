/- Bridge.Close.Hd (PROGCK-ALT-A): `hdB` for every record of `groupsOf kf o`, from `progOkB`, the remaining
`ProgCk` name conjuncts (every record name a `closeName`, `recNames` Nodup) and two decided facts about the prelude
table. Replaces the `ProgCk` conjunct `R.all (·.all (hdB tabF))`. -/
import Bridge.Close.Stored

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.NanoLDen (ltC decC bleC natModC litC big u64ofC boolC boolTy)
open Bridge.Real.NanoDen (u64C ofNatNatC)

theorem dfold_elems : ∀ (xs acc : List RK), ∀ y ∈ xs.foldl dstep acc, y ∈ acc ∨ y ∈ xs
  | [], _, _, h => .inl h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases dfold_elems xs _ y h with h | h
    · unfold dstep at h; split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

/-! ## let-freeness -/

theorem lfree_apps : ∀ (as : List Expr) (f : Expr), letFree f = true → (∀ a ∈ as, letFree a = true) →
    letFree (Engine.apps f as) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => lfree_apps as (.app f a) (by simp [letFree, hf, ha a List.mem_cons_self])
      (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem lfree_tr : ∀ x : X, letFree (tr x) = true
  | .bv _ | .c _ _ | .nat _ => rfl
  | .app f a => by simp [tr, letFree, lfree_tr f, lfree_tr a]
  | .lam t b => by simp [tr, letFree, lfree_tr t, lfree_tr b]
  | .pi t b => by simp [tr, letFree, lfree_tr t, lfree_tr b]
  | .lt _ t v b => by simp [tr, letFree, lfree_tr t, lfree_tr v, lfree_tr b]

theorem lfree_trS (s : Sh) : letFree (trS s) = true := lfree_tr _

theorem lfree_bvarsE : ∀ n, ∀ a ∈ bvarsE n, letFree a = true
  | 0, _, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact lfree_bvarsE n a h

theorem lfree_bvarsE2 : ∀ n, ∀ a ∈ bvarsE2 n, letFree a = true
  | 0, _, h => by simp [bvarsE2] at h
  | n + 1, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact lfree_bvarsE2 n a h

theorem lfree_decOf {a b : Expr} (ha : letFree a = true) (hb : letFree b = true) : letFree (decOf a b) = true := by
  unfold decOf
  split
  · simp_all [letFree]
  · simp_all [letFree]
  · exact hb

theorem lfree_N (d : Name) : ∀ (i : Nat) (Γ : List Sh) (x : X), letFree (N d i Γ x) = true := by
  intro i Γ x
  induction i, Γ, x using N.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 => simp [N, letFree, lfree_tr]
  | case5 => simp [N, letFree, lfree_tr]
  | case6 i Γ nd t v b ih =>
    rw [N]; apply lfree_apps _ _ rfl
    intro a ha; rcases List.mem_append.mp ha with ha | ha
    · exact lfree_bvarsE _ a ha
    · simp at ha; subst ha; exact ih
  | case7 i Γ ls A B Mo v _ _ _ ih =>
    rw [N]; apply lfree_apps _ _ rfl
    intro a ha; rcases List.mem_append.mp ha with ha | ha
    · exact lfree_bvarsE _ a ha
    · simp at ha; subst ha; exact ih
  | case8 i Γ ls T c dd t f ihc ihd =>
    rw [N]; apply lfree_apps _ _ rfl
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact lfree_tr _
    · exact ihc
    · exact lfree_decOf ihc ihd
    · exact lfree_apps _ _ rfl (lfree_bvarsE _)
    · exact lfree_apps _ _ rfl (lfree_bvarsE _)
  | case9 i Γ f a _ _ ihf iha => rw [N] <;> first | assumption | simp [letFree, ihf, iha]

theorem lfree_substB {as : List Expr} (has : ∀ a ∈ as, letFree a = true) :
    ∀ e : Expr, letFree e = true → letFree (substB as e) = true
  | .bvar j, _ => by
    simp only [substB, List.getD_eq_getElem?_getD]
    cases h : as[j]? with
    | none => rfl
    | some a => exact has a (List.mem_of_getElem? h)
  | .app f a, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [substB, letFree, lfree_substB has f h.1, lfree_substB has a h.2]
  | .sort _, h | .const _ _, h | .lit _, h | .fvar _ _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _, h
  | .proj _ _ _, h => by simpa [substB] using h

theorem lfree_piV : ∀ (Ts : List Expr) (B : Expr), (∀ T ∈ Ts, letFree T = true) → letFree B = true →
    letFree (piV Ts B) = true
  | [], _, _, hB => hB
  | T :: Ts, B, hT, hB => by
    show letFree (.forallE T (piV Ts B) _) = true
    simp [letFree, hT T List.mem_cons_self, lfree_piV Ts B (fun T' h => hT T' (List.mem_cons_of_mem _ h)) hB]

theorem lfree_eqE {u : Level} {S a b : Expr} (hS : letFree S = true) (ha : letFree a = true) (hb : letFree b = true) :
    letFree (eqE u S a b) = true := by simp [eqE, letFree, hS, ha, hb]

theorem lfree_auxThm_stmt {name : Name} {Ts : List Sh} {S : Sh} {rhs : Expr} (hr : letFree rhs = true) :
    letFree (auxThm name Ts S rhs).stmt = true := by
  simp only [auxThm, Thm.stmt]
  exact lfree_piV _ _ (fun T hT => by simp only [List.mem_reverse, List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact lfree_trS s)
    (lfree_eqE (lfree_trS _) (lfree_apps _ _ rfl (lfree_bvarsE _)) hr)

theorem lfree_casesThm_stmt {name : Name} {Γ : List Sh} {l r S : Sh} {rhs : Expr} (hr : letFree rhs = true) :
    letFree (casesThm name Γ l r S rhs).stmt = true := by
  simp only [casesThm, Thm.stmt]
  refine lfree_piV _ _ (fun T hT => by simp only [List.mem_reverse, List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact lfree_trS s)
    (lfree_eqE (lfree_trS _) (lfree_apps _ _ rfl (fun a ha => ?_)) hr)
  rcases List.mem_append.mp ha with ha | ha
  · exact lfree_bvarsE2 _ a ha
  · simp only [List.mem_singleton] at ha; subst ha
    exact lfree_apps _ _ rfl (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> first | exact lfree_trS _ | rfl)

/-- the forms of an aux equation -/
def AuxForm (t : Thm) : Prop :=
  (∃ s, t ∈ iteThms s) ∨ (∃ name Ts S rhs, Gen.auxName? (name.str "eq") = some name ∧
    letFree rhs = true ∧ t = auxThm name Ts S rhs) ∨
  (∃ name Γ l r S rhs, Gen.auxName? (name.str "eq") = some name ∧ letFree rhs = true ∧ t = casesThm name Γ l r S rhs)

theorem aux_form (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (e : X), ∀ t ∈ auxEqs sig k d i Γ e, AuxForm t := by
  intro i Γ e
  induction i, Γ, e using auxEqs.induct with
  | case1 i Γ nd T v b ihv ihb =>
    intro t ht
    rw [auxEqs] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ihv t ht
    · split at ht
      · rename_i sv hsv
        split at ht
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact .inr (.inl ⟨_, _, _, _, kname_aux d i, lfree_N _ _ _ _, rfl⟩)
          · exact ihb sv t ht
        · simp at ht
      · simp at ht
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro t ht
    rw [auxEqs] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ihv t ht
    · split at ht
      · rename_i l r hlr
        split at ht
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact .inr (.inr ⟨_, _, _, _, _, _, kname_aux d i, lfree_N _ _ _ _, rfl⟩)
          · exact ihb l r t ht
        · simp at ht
      · simp at ht
  | case3 i Γ ls T c dd tt f ihc iht ihf =>
    intro t ht
    rw [auxEqs] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ihc t ht
    · split at ht
      · rename_i s hs
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .inr (.inl ⟨_, _, _, _, kbname_aux d i true, lfree_N _ _ _ _, rfl⟩)
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .inr (.inl ⟨_, _, _, _, kbname_aux d i false, lfree_N _ _ _ _, rfl⟩)
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact .inl ⟨s, ht⟩
          · exact iht t ht
        · exact ihf t ht
      · simp at ht
  | case4 i Γ f a hnc hni ihf iha =>
    intro t ht
    have e : auxEqs sig k d i Γ (.app f a) = auxEqs sig k d (i + 1) Γ f ++ auxEqs sig k d (i + 1 + size f) Γ a := by
      rw [auxEqs] <;> assumption
    rw [e] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ihf t ht
    · exact iha t ht
  | case5 e i Γ h1 h2 h3 h4 =>
    intro t ht
    have : auxEqs sig k d i Γ e = [] := by rw [auxEqs] <;> assumption
    rw [this] at ht; simp at ht

/-! ## uniqueness from `Nodup recNames` -/

theorem inj_nodup {α β : Type} (f : α → β) : ∀ {L : List α}, (L.map f).Nodup → ∀ {x y}, x ∈ L → y ∈ L → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: L, hnd, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'; exact absurd he.symm (hnd.1 y hy')
    · subst hy'; exact absurd he (hnd.1 x hx')
    · exact inj_nodup f hnd.2 hx' hy' he

theorem uniq {R : List (List Ent)} (hnd : (recNames R).Nodup) {g1 g2 : List Ent} (hg1 : g1 ∈ R) (hg2 : g2 ∈ R)
    {e1 e2 : Ent} (h1 : e1 ∈ g1) (h2 : e2 ∈ g2) (hn : e1.name = e2.name) : e1 = e2 := by
  have : recNames R = R.flatten.map Ent.name := by
    simp only [recNames, List.flatMap_def, List.map_flatten, List.map_map]; rfl
  rw [this] at hnd
  exact inj_nodup Ent.name hnd (List.mem_flatten.mpr ⟨_, hg1, h1⟩) (List.mem_flatten.mpr ⟨_, hg2, h2⟩) hn

/-- a generated record's entry is in `groupsOf` -/
theorem ent_mem {kf : Nat} {o : List (String × X × X)} {x : RK} (hx : x ∈ o.flatMap (defRecs (sigOf o) kf))
    {en : Ent} (h : en ∈ x.toG) : ∃ g ∈ groupsOf kf o, en ∈ g := by
  obtain ⟨g, hg, rfl⟩ := gen_mem hx
  exact ⟨_, hg, h⟩


/-! ## every entry of a generated record is let-free -/

theorem lfree_sc (k : Nat) : ∀ e : Expr, sc k e = true → letFree e = true
  | .app f a, h => by simp only [sc, Bool.and_eq_true] at h; simp [letFree, lfree_sc k f h.1, lfree_sc k a h.2]
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _, h | .proj _ _ _, h => by simp [sc] at h

theorem lfree_ite (s : Sh) : ∀ t ∈ iteThms s, letFree t.stmt = true := by
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Thm.stmt, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, piV, Bridge.piN, nev, Bridge.eqE, letFree, lfree_trS,
    iteTC, condTC, ltNC, decNC, natBeqC, deqUC, deqNC, Engine.apps, ltC, decC, bleC, natModC, litC, u64ofC, boolC,
    ofNatNatC, eqBC, beqUC, beqNatC, Bridge.Real.Tiny.natC] <;> decide

/-- the components of an equation are let-free -/
def LfThm (t : Thm) : Prop :=
  (∀ T ∈ t.Ts, letFree T = true) ∧ letFree t.S = true ∧ letFree t.lhs = true ∧ letFree t.rhs = true

theorem lfree_stmt {t : Thm} (h : LfThm t) : letFree t.stmt = true :=
  lfree_piV _ _ h.1 (lfree_eqE h.2.1 h.2.2.1 h.2.2.2)

theorem lfree_sub_app {f a : Expr} (h : letFree (.app f a) = true) : letFree f = true ∧ letFree a = true := by
  simpa [letFree] using h

theorem lfree_pmk {e : Expr} (he : letFree e = true) {A B : Expr} (h : (Gen.lastArg e).bind Gen.pmkArgs? = some (A, B)) :
    letFree A = true ∧ letFree B = true := by
  cases e with
  | app f a =>
    simp only [Gen.lastArg, Option.bind_some] at h
    have ha := (lfree_sub_app he).2
    unfold Gen.pmkArgs? at h
    split at h
    · cases h
      have h1 := lfree_sub_app ha
      have h2 := lfree_sub_app h1.1
      have h3 := lfree_sub_app h2.1
      have h4 := lfree_sub_app h3.1
      exact ⟨h4.2, h3.2⟩
    · cases h
  | _ => simp [Gen.lastArg] at h

theorem lfree_take {L : List Expr} (h : ∀ T ∈ L, letFree T = true) (n : Nat) : ∀ T ∈ L.take n, letFree T = true :=
  fun T hT => h T (List.mem_of_mem_take hT)

theorem lfree_thmRK {t : Thm} (ht : LfThm t) {x : RK} (hx : thmRK t = some x) : ∀ en ∈ x.toG, letFree en.ty = true := by
  unfold thmRK at hx
  split at hx
  · cases hx
  · rename_i k _
    split at hx
    · rename_i A B hAB
      cases hx
      have hA := lfree_pmk ht.2.2.1 hAB
      intro en hen
      simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
      rcases hen with rfl | rfl
      · exact lfree_piV _ _ (fun T hT => by
          rcases List.mem_append.mp hT with hT | hT
          · exact lfree_take ht.1 _ T hT
          · simp only [List.mem_singleton] at hT; subst hT
            exact lfree_apps _ _ rfl (fun b hb => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact hA.1
              · exact hA.2)) ht.2.1
      · refine lfree_piV _ _ (fun T hT => ?_) (lfree_eqE ht.2.1 (lfree_apps _ _ rfl (fun a ha => ?_)) ht.2.2.2)
        · rcases List.mem_append.mp hT with hT | hT
          · exact lfree_take ht.1 _ T hT
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
            rcases hT with rfl | rfl
            · exact hA.1
            · exact hA.2
        · rcases List.mem_append.mp ha with ha | ha
          · exact lfree_bvarsE2 _ a ha
          · simp only [List.mem_singleton] at ha; subst ha
            exact lfree_apps _ _ rfl (fun b hb => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · exact hA.1
              · exact hA.2
              · rfl
              · rfl)
    · cases hx
      intro en hen
      simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
      rcases hen with rfl | rfl
      · exact lfree_piV _ _ ht.1 ht.2.1
      · exact lfree_stmt ht

theorem lfree_trS_list (Ts : List Sh) : ∀ T ∈ Ts.map trS, letFree T = true := by
  intro T hT; simp only [List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact lfree_trS s

theorem auxForm_lf {t : Thm} (h : AuxForm t) : LfThm t := by
  rcases h with ⟨s, hs⟩ | ⟨name, Ts, S, rhs, -, hr, rfl⟩ | ⟨name, Γ, l, r, S, rhs, -, hr, rfl⟩
  · simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, lfree_trS _, ?_, ?_⟩ <;>
    simp [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, letFree, lfree_trS, Bridge.eqE,
      iteTC, condTC, ltNC, decNC, natBeqC, deqUC, deqNC, Engine.apps, ltC, decC, bleC, natModC, litC, u64ofC, boolC,
      ofNatNatC, eqBC, beqUC, beqNatC, Bridge.Real.Tiny.natC] <;> decide
  · refine ⟨fun T hT => ?_, lfree_trS _, lfree_apps _ _ rfl (lfree_bvarsE _), hr⟩
    simp only [auxThm, List.mem_reverse] at hT; exact lfree_trS_list _ T hT
  · refine ⟨fun T hT => ?_, lfree_trS _, lfree_apps _ _ rfl (fun a ha => ?_), hr⟩
    · simp only [casesThm, List.mem_reverse] at hT; exact lfree_trS_list _ T hT
    · rcases List.mem_append.mp ha with ha | ha
      · exact lfree_bvarsE2 _ a ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact lfree_apps _ _ rfl (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl <;> first | exact lfree_trS _ | rfl)

theorem lfree_itRK {t : Thm} {x : RK} (hx : itRK t = some x) : ∀ en ∈ x.toG, letFree en.ty = true := by
  unfold itRK at hx
  split at hx
  · split at hx
    · rename_i a b _
      cases hx
      intro en hen
      simp only [RK.toG, iteRecs, List.map_map, List.mem_map, Function.comp] at hen
      obtain ⟨t', ht', rfl⟩ := hen
      exact lfree_ite _ t' ht'
    · cases hx
  · cases hx

theorem lfree_auxRec {sig : String → Option (List Sh × Sh)} {kf : Nat} {d : Name} {i : Nat} {Γ : List Sh} {b : X}
    {x : RK} (hx : x ∈ (auxEqs sig kf d i Γ b).reverse.filterMap thmRK) : ∀ en ∈ x.toG, letFree en.ty = true := by
  obtain ⟨t, ht, hxt⟩ := List.mem_filterMap.mp hx
  exact lfree_thmRK (auxForm_lf (aux_form sig kf d i Γ b t (List.mem_reverse.mp ht))) hxt

/-- **every entry of a generated record is let-free** -/
theorem ent_lf (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) :
    ∀ x ∈ defRecs sig kf e, ∀ en ∈ x.toG, letFree en.ty = true := by
  obtain ⟨n, ty, val⟩ := e
  intro x hx
  unfold defRecs at hx
  simp only at hx
  split at hx
  · rename_i ps res _
    split at hx
    · rename_i b _
      split at hx
      · rename_i ls Mo fi z T s
        split at hx
        · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
          rcases hx with (⟨t, -, ht⟩ | hx) | rfl
          · exact lfree_itRK ht
          · exact lfree_auxRec (List.mem_filterMap.mpr hx)
          · intro en hen
            simp only [RK.toG, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map, List.not_mem_nil,
              or_false] at hen
            rcases hen with rfl | ⟨g, ⟨y, hy, rfl⟩, hen⟩ | rfl | rfl
            · exact lfree_piV _ _ (lfree_trS_list _) (lfree_trS _)
            · exact lfree_auxRec hy en hen
            · refine lfree_piV _ _ (lfree_trS_list _) (lfree_eqE (lfree_trS _) (lfree_apps _ _ rfl (fun a ha => ?_))
                (lfree_substB (fun a ha => ?_) _ (lfree_N _ _ _ _)))
              · rcases List.mem_cons.mp ha with rfl | ha
                · rfl
                · exact lfree_bvarsE _ a ha
              · rcases List.mem_append.mp ha with ha | ha
                · simp only [List.mem_map] at ha; obtain ⟨i, -, rfl⟩ := ha; rfl
                · simp at ha; subst ha; rfl
            · refine lfree_piV _ _ (lfree_trS_list _) (lfree_eqE (lfree_trS _) (lfree_apps _ _ rfl (fun a ha => ?_))
                (lfree_substB (fun a ha => ?_) _ (lfree_N _ _ _ _)))
              · rcases List.mem_cons.mp ha with rfl | ha
                · rfl
                · exact lfree_bvarsE _ a ha
              · simp only [loopSub, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton,
                  List.not_mem_nil, or_false] at ha
                rcases ha with rfl | ⟨i, -, rfl⟩ | rfl <;> rfl
        · simp at hx
      · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
        rcases hx with (⟨t, -, ht⟩ | hx) | rfl
        · exact lfree_itRK ht
        · exact lfree_auxRec (List.mem_filterMap.mpr hx)
        · intro en hen
          simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
          rcases hen with rfl | rfl
          · exact lfree_piV _ _ (lfree_trS_list _) (lfree_trS _)
          · exact lfree_piV _ _ (lfree_trS_list _) (lfree_eqE (lfree_trS _) (lfree_apps _ _ rfl (lfree_bvarsE _)) (lfree_N _ _ _ _))
    · simp at hx
  · simp at hx


/-! ## the program heads are the heads of generated records -/

theorem headSc_closed {Ts : List Expr} {B : Expr} (hT : ∀ T ∈ Ts, sc 0 T = true) (hB : sc 0 B = true) :
    headSc ⟨[], Ts, B⟩ = true := by
  unfold headSc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun i hi => ?_, sc_mono (Nat.zero_le _) hB⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact sc_mono (Nat.zero_le _) (hT _ (List.getElem_mem hi))

theorem sc_trS_list (Ts : List Sh) : ∀ T ∈ Ts.map trS, sc 0 T = true := by
  intro T hT; simp only [List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact GenIte.sc_trS s

/-- an accepted def's own record has its head -/
theorem own_d (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (h : Gen.entryOkB sig kf (n, ty, val) = true) {ps : List Sh} {res : Sh} (hs : sigTy ty = some (ps, res)) :
    ∃ x ∈ defRecs sig kf (n, ty, val), ∃ v hint, Ent.d (trName n) (piV (ps.map trS) (trS res)) v hint ∈ x.toG := by
  unfold Gen.entryOkB at h
  unfold defRecs
  simp only at h ⊢
  rw [hs] at h ⊢; simp only at h ⊢
  cases hb : strip ps.length val with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h; simp only [Bool.and_eq_true] at h ⊢
    have hbo := h.2
    unfold Gen.bodyOkB at hbo
    split
    · rename_i ls Mo fi z T s
      have hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt := by
        simp [GenR.noNC, GenR.outside] at hbo
        exact hbo.1.1.1.1.1.1
      rw [if_pos hc]
      refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
      obtain ⟨-, hhd⟩ := hc
      cases ps with
      | nil => simp at hhd
      | cons p rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact ⟨loopValX n rest res z s, .regular 1, by simp [RK.toG]⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, Gen.lamV (ps.map trS) (tr b), .regular 1,
        by simp [RK.toG]⟩

theorem auxName_ite {a : String} (s : Sh) : Gen.auxName? (.str (.str .anonymous a) (shN s)) = none :=
  auxName_str (shN_ne_eq s)

/-- an aux head of a non-`ite` aux equation is its `thmRK` record's head -/
theorem aux_d {t : Thm} (hf : AuxForm t) {k : Name} {h : Head} (hh : Gen.auxHead t = some (k, h)) :
    ∃ x, thmRK t = some x ∧ (∃ v hint, Ent.d k (piV h.Ts h.B) v hint ∈ x.toG) ∧ h.ps = [] ∧ headSc h = true := by
  rcases hf with ⟨s, hs⟩ | ⟨name, Ts, S, rhs, hk0, -, rfl⟩ | ⟨name, Γ, l, r, S, rhs, hk0, -, rfl⟩
  · exfalso
    have hk := auxHead_name hh
    simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, nm,
      auxName_ite] at hk
  · have hk : Gen.auxName? (auxThm name Ts S rhs).n = some name := hk0
    have hp := pmk_aux name Ts.length
    have hhd : Gen.auxHead (auxThm name Ts S rhs) = some (name, ⟨[], (auxThm name Ts S rhs).Ts, (auxThm name Ts S rhs).S⟩) := by
      unfold Gen.auxHead; rw [hk]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [show (auxThm name Ts S rhs).lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, hp]
    rw [hhd] at hh; cases hh
    refine ⟨?x, ?h1, ?h2, rfl, headSc_closed ?h3 (GenIte.sc_trS _)⟩
    case h1 =>
      unfold thmRK; rw [hk]; simp only
      rw [show (auxThm _ Ts S rhs).lhs = Engine.apps (.const _ []) (bvarsE Ts.length) from rfl, hp]
    case h2 => simp [RK.toG]
    case h3 => intro T hT; simp only [auxThm, List.mem_reverse] at hT; exact sc_trS_list _ T hT
  · have hk : Gen.auxName? (casesThm name Γ l r S rhs).n = some name := hk0
    have hp : (Gen.lastArg (casesThm name Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
      show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
        Gen.pmkArgs? = _
      rw [apps_snoc]; rfl
    have hT : (casesThm name Γ l r S rhs).Ts = (Γ.map trS).reverse ++ [trS l, trS r] := by
      simp [casesThm, List.map_cons, List.reverse_cons]
    have htake : (casesThm name Γ l r S rhs).Ts.take ((casesThm name Γ l r S rhs).Ts.length - 2) =
        (Γ.map trS).reverse := by
      rw [hT]; simp
    unfold Gen.auxHead at hh; rw [hk] at hh; simp only [Option.bind_eq_bind, Option.bind_some] at hh
    rw [hp] at hh; simp only [Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    refine ⟨?y, ?g1, ?g2, rfl, headSc_closed ?g3 (GenIte.sc_trS _)⟩
    case g1 => unfold thmRK; rw [hk]; simp only; rw [hp]
    case g2 => simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false]; rw [htake]; simp; rfl
    case g3 =>
      intro T hT
      rw [htake] at hT
      rcases List.mem_append.mp hT with hT | hT
      · simp only [List.mem_reverse] at hT; exact sc_trS_list _ T hT
      · simp only [List.mem_singleton] at hT; subst hT
        simp [Engine.apps, sc, GenIte.sc_trS]

/-- every aux head of a def's equations is the head of one of the def's records -/
theorem def_heads (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    {t : Thm} (ht : t ∈ defEqs sig kf (n, ty, val)) {k : Name} {h : Head} (hh : Gen.auxHead t = some (k, h)) :
    ∃ x ∈ defRecs sig kf (n, ty, val), (∃ v hint, Ent.d k (piV h.Ts h.B) v hint ∈ x.toG) ∧ h.ps = [] ∧
      headSc h = true := by
  have hkn := auxName_eq (auxHead_name hh)
  unfold defEqs at ht
  unfold defRecs
  simp only at ht ⊢
  cases hs : sigTy ty with
  | none => rw [hs] at ht; simp at ht
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at ht; simp only at ht ⊢
    cases hb : strip ps.length val with
    | none => rw [hb] at ht; simp at ht
    | some b =>
      rw [hb] at ht; simp only at ht ⊢
      split
      · rename_i ls Mo fi z T s
        split at ht
        rotate_left
        · rename_i hx; exact (hx _ _ _ _ _ _ rfl).elim
        rename_i heq
        cases heq
        by_cases hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt
        · rw [if_pos hc] at ht ⊢
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | rfl | ht | ht
          · simp at hkn
          · simp at hkn
          · obtain ⟨x, hx, hd, hps, hsc⟩ := aux_d (aux_form sig kf _ _ _ _ t ht) hh
            exact ⟨x, List.mem_append_left _ (List.mem_append_right _
              (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hx⟩)), hd, hps, hsc⟩
          · obtain ⟨x, hx, ⟨v, hint, hd⟩, hps, hsc⟩ := aux_d (aux_form sig kf _ _ _ _ t ht) hh
            refine ⟨_, List.mem_append_right _ List.mem_cons_self, ⟨v, hint, ?_⟩, hps, hsc⟩
            simp only [RK.toG, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map]
            exact .inr (.inl ⟨_, ⟨x, List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hx⟩, rfl⟩, hd⟩)
        · rw [if_neg hc] at ht; simp at ht
      · rename_i hnl
        split at ht
        · exact absurd rfl (hnl _ _ _ _ _ _)
        · rcases List.mem_cons.mp ht with ht | ht
          · -- the def's own equation: its aux head is the def's own head
            have hn' : t.n = (trName n).str "eq" := by rw [ht]
            rw [hn'] at hkn
            simp only [Name.str.injEq, and_true] at hkn
            subst hkn
            have hl : t.lhs = Engine.apps (.const (trName n) []) (bvarsE ps.length) := by rw [ht]
            have hTs : t.Ts = ps.map trS := by rw [ht]
            have hS : t.S = trS res := by rw [ht]
            have hk' := auxHead_name hh
            have hhd : Gen.auxHead t = some (trName n, ⟨[], t.Ts, t.S⟩) := by
              unfold Gen.auxHead; rw [hk']; simp only [Option.bind_eq_bind, Option.bind_some]
              rw [hl, pmk_aux]
            rw [hhd] at hh
            simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hh
            subst hh
            refine ⟨_, List.mem_append_right _ List.mem_cons_self,
              ⟨Gen.lamV (ps.map trS) (tr b), .regular 1, by simp [RK.toG, hTs, hS]⟩, rfl, ?_⟩
            rw [hTs, hS]; exact headSc_closed (sc_trS_list _) (GenIte.sc_trS _)
          · obtain ⟨x, hx, hd, hps, hsc⟩ := aux_d (aux_form sig kf _ _ _ _ t ht) hh
            exact ⟨x, List.mem_append_left _ (List.mem_append_right _
              (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hx⟩)), hd, hps, hsc⟩


/-- **every program head is the head of a generated record** -/
theorem ph_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true) :
    ∀ p ∈ Gen.progHeadsF kf o, ∃ x ∈ o.flatMap (defRecs (sigOf o) kf),
      (∃ v hint, Ent.d p.1 (piV p.2.Ts p.2.B) v hint ∈ x.toG) ∧ p.2.ps = [] ∧ headSc p.2 = true := by
  have hent : ∀ e ∈ o, Gen.entryOkB (sigOf o) kf e = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨⟨n, ty, val⟩, he, hep⟩ := List.mem_filterMap.mp hp
    cases hs : sigTy ty with
    | none => simp only [hs, Option.map_none] at hep; cases hep
    | some q =>
      obtain ⟨ps, res⟩ := q
      simp only [hs, Option.map_some, Option.some.injEq] at hep
      subst hep
      obtain ⟨x, hx, hd⟩ := own_d (sigOf o) kf n ty val (hent _ he) hs
      exact ⟨x, List.mem_flatMap.mpr ⟨_, he, hx⟩, hd, rfl, headSc_closed (sc_trS_list _) (GenIte.sc_trS _)⟩
  · obtain ⟨t, htm, htp⟩ := List.mem_filterMap.mp hp
    obtain ⟨⟨n, ty, val⟩, he, ht⟩ := List.mem_flatMap.mp htm
    obtain ⟨x, hx, hd⟩ := def_heads (sigOf o) kf n ty val ht htp
    exact ⟨x, List.mem_flatMap.mpr ⟨_, he, hx⟩, hd⟩

def mHead : Head := ⟨[], [trS .ls], trS .ls⟩

/-- `m`'s program head is the prelude table's `m` head -/
theorem m_head {kf : Nat} {o : List (String × X × X)} (h : Gen.progOkB kf o = true) :
    (nm "m", mHead) ∈ Gen.progHeadsF kf o := by
  have hx := Gen.main_of h
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    have hx' : xshApp (sigOf o) (xsh (sigOf o) k) [.ls] (ExprSpec.apps (.c "m" []) [.bv 0]) = some .ls := hx
    obtain ⟨ps, hm, hs⟩ := xshApp_call (by decide) hx'
    have hps : ps = [.ls] := by
      cases k with
      | zero => simp [xsh] at hm
      | succ k => simp [xsh] at hm; exact hm.symm
    subst hps
    rcases hs with hs | ⟨-, hp⟩
    · simp only [sigOf, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨ty, body⟩, hl, hty⟩ := hs
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, GenCases.lookup_mem hl, by
        simp only [hty, Option.map_some]; rfl⟩)
    · have := primSig_names hp; simp at this

theorem fragPre_close : ((Gen.fragPre ++ deqHeads).filter (fun p => closeName p.1)) = [(nm "m", mHead)] := by
  decide +kernel

theorem pre_close {p : Name × Head} (hp : p ∈ Gen.fragPre ++ deqHeads) (hc : closeName p.1 = true) :
    p = (nm "m", mHead) := by
  have : p ∈ (Gen.fragPre ++ deqHeads).filter (fun p => closeName p.1) := List.mem_filter.mpr ⟨hp, hc⟩
  rw [fragPre_close] at this; simpa using this

/-- **`hdB` for every record** -/
theorem hd_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true)
    (hfr : (recNames (groupsOf kf o)).all closeName = true) (hnd : (recNames (groupsOf kf o)).Nodup) :
    ∀ g ∈ groupsOf kf o, ∀ en ∈ g, hdB (closeTab (Gen.progHeadsF kf o)) en = true := by
  intro g hg en hen
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  have hy' : y ∈ o.flatMap (defRecs (sigOf o) kf) := by
    rcases dfold_elems _ [] y hy with h | h
    · simp at h
    · exact h
  obtain ⟨e, he, hye⟩ := List.mem_flatMap.mp hy'
  have hlf := ent_lf (sigOf o) kf e y hye en hen
  have hname : en.name ∈ recNames (groupsOf kf o) := List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr ⟨en, hen, rfl⟩⟩
  have hcl : closeName en.name = true := List.all_eq_true.mp hfr _ hname
  -- a program head `(k, h)` gives an entry `.d k (piV h.Ts h.B)` of the records
  have phd : ∀ p ∈ Gen.progHeadsF kf o, ∃ g' ∈ groupsOf kf o, ∃ v hint, Ent.d p.1 (piV p.2.Ts p.2.B) v hint ∈ g' ∧
      p.2.ps = [] ∧ headSc p.2 = true := by
    intro p hp
    obtain ⟨x, hx, ⟨v, hint, hd⟩, hps, hsc⟩ := ph_rec hprog p hp
    obtain ⟨g', hg', hm⟩ := ent_mem hx hd
    exact ⟨g', hg', v, hint, hm, hps, hsc⟩
  -- the table's entry at a record name is a program head
  have tab : ∀ {k : Name} {hd : Head}, closeTab (Gen.progHeadsF kf o) k = some hd → closeName k = true →
      (k, hd) ∈ Gen.progHeadsF kf o := by
    intro k hd hl hc
    have hm := GenTabs.lookup_mem' hl
    simp only [closeTabL, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · have := pre_close (List.mem_append_left _ hm) hc
      simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this; exact m_head hprog
    · have := pre_close (List.mem_append_right _ hm) hc
      simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this; exact m_head hprog
    · exact hm
  unfold hdB
  rw [hlf, Bool.true_and]
  cases en with
  | d k T v hint =>
    simp only
    cases hl : closeTab (Gen.progHeadsF kf o) k with
    | none => rfl
    | some hd =>
      simp only
      obtain ⟨g', hg', v', hint', hm, hps, hsc⟩ := phd _ (tab hl hcl)
      have := uniq hnd hg hg' hen hm rfl
      simp only [Ent.d.injEq] at this
      rw [hps, ← this.2.1, hsc]; simp
  | t n st pf =>
    simp only
    cases hl : closeTab (Gen.progHeadsF kf o) n with
    | none => rfl
    | some hd =>
      exfalso
      obtain ⟨g', hg', v', hint', hm, -, -⟩ := phd _ (tab hl hcl)
      have := uniq hnd hg hg' hen hm rfl
      cases this


end Bridge.Close
