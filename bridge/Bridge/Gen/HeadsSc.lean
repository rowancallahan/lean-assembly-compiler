import Bridge.Gen.AuxTab

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- closed telescope and result, and closed `Prod.mk` type arguments -/
def GoodSc (t : Thm) : Prop :=
  t.Ts.all (sc 0) = true ∧ sc 0 t.S = true ∧ ∀ A B, (lastArg t.lhs).bind pmkArgs? = some (A, B) → sc 0 A = true ∧ sc 0 B = true

theorem goodSc_auxThm (k : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : GoodSc (auxThm k Ts S rhs) := by
  refine ⟨?_, GenNorm.sc_trS S, ?_⟩
  · simp only [auxThm, List.all_eq_true, List.mem_reverse, List.mem_map]
    rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
  · intro A B h
    exfalso
    have : (lastArg (auxThm k Ts S rhs).lhs).bind pmkArgs? = none := by
      show (lastArg (Engine.apps (.const k []) (bvarsE Ts.length))).bind pmkArgs? = none
      rcases Bridge.Gen.InferN.lastArg_bvarsE k Ts.length with h | h <;> rw [h] <;> rfl
    rw [this] at h; cases h

theorem goodSc_cases (k : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr) : GoodSc (casesThm k Γ l r S rhs) := by
  refine ⟨?_, GenNorm.sc_trS S, ?_⟩
  · simp only [casesThm, List.all_eq_true, List.mem_reverse, List.mem_map]
    rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
  · intro A B h
    have : (lastArg (casesThm k Γ l r S rhs).lhs).bind pmkArgs? = some (trS l, trS r) := by
      show (lastArg (Engine.apps (.const k []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind pmkArgs? = _
      generalize bvarsE2 Γ.length = L
      suffices ∀ (g : Expr), (lastArg (Engine.apps g (L ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind pmkArgs? = some (trS l, trS r) from this _
      induction L with
      | nil => intro g; rfl
      | cons a L ih => intro g; exact ih _
    rw [this] at h; cases h
    exact ⟨GenNorm.sc_trS l, GenNorm.sc_trS r⟩

theorem goodSc_ite (s : Sh) : ∀ t ∈ iteThms s, GoodSc t := by
  intro t ht
  have hs := GenNorm.sc_trS s
  have hn : sc 0 Tiny.natC = true := by decide
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨?_, hs, ?_⟩ <;> first
    | (simp [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, hs, hn]; done)
    | (intro A B h; cases h)
    | skip

theorem lastApps (a : Expr) : ∀ (L : List Expr) (g : Expr), ∃ x, x ∈ a :: L ∧ lastArg (Engine.apps g (a :: L)) = some x
  | [], g => ⟨a, by simp, rfl⟩
  | b :: L, g => by
    obtain ⟨x, hx, h⟩ := lastApps b L (.app g a)
    exact ⟨x, by rcases List.mem_cons.1 hx with h | h <;> simp [h], h⟩

theorem pmk_none_bvarsE (n : Nat) : ∀ x ∈ bvarsE n, pmkArgs? x = none := by
  induction n with
  | zero => intro x hx; cases hx
  | succ n ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact ih x hx

theorem pmk_none_of_mem (a : Expr) (n : Nat) (hn : pmkArgs? a = none) :
    ∀ x ∈ a :: bvarsE n, pmkArgs? x = none := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hn
  · exact pmk_none_bvarsE n x hx

/-- the last argument of a call with one argument put at place `c` is one of its arguments -/
theorem lastApps_mv (c : Nat) (x : Expr) (l : List Expr) (f : Expr) : ∃ y ∈ x :: l, lastArg (Engine.apps f (mv c (x :: l))) = some y := by
  cases h : mv c (x :: l) with
  | nil => have := congrArg List.length h; simp [mv_length] at this
  | cons a L =>
    obtain ⟨y, hy, hl⟩ := lastApps a L f
    exact ⟨y, mv_mem.1 (h ▸ hy), hl⟩

theorem goodSc_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, GoodSc t := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact goodSc_auxThm _ _ _ _
          · exact ihb _ u hu
        · cases hu
      · cases hu
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact goodSc_cases _ _ _ _ _ _
          · exact ihb _ _ u hu
        · cases hu
      · cases hu
  | case3 i Γ ls T c dd t f ihc iht ihf =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihc u hu
    · split at hu
      · simp only [List.mem_cons, List.mem_append, or_assoc] at hu
        rcases hu with h | h | h | h | h
        · subst h; exact goodSc_auxThm _ _ _ _
        · subst h; exact goodSc_auxThm _ _ _ _
        · exact goodSc_ite _ u h
        · exact iht u h
        · exact ihf u h
      · cases hu
  | case4 i Γ f a h1 h2 ihf iha =>
    intro u hu; rw [auxEqs.eq_4 _ _ _ _ _ f a h1 h2] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihf u hu
    · exact iha u hu
  | case5 x i Γ h1 h2 h3 h4 =>
    intro u hu; rw [auxEqs.eq_5 _ _ _ _ _ _ h1 h2 h3 h4] at hu; cases hu

theorem goodSc_defEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X) :
    ∀ t ∈ defEqs sig k e, GoodSc t := by
  obtain ⟨n, ty, val⟩ := e
  intro t ht
  unfold defEqs at ht
  dsimp only at ht
  have base : ∀ (name : Name) (ps : List Sh) (res : Sh) (rhs : Expr) (Ts : List Sh),
      Ts = ps → GoodSc ⟨name.str "eq", ps.map trS, AddOne.L1, trS res,
        Engine.apps (.const name []) (bvarsE ps.length), rhs⟩ := by
    intro name ps res rhs _ _
    refine ⟨?_, GenNorm.sc_trS res, ?_⟩
    · simp only [List.all_eq_true, List.mem_map]
      rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
    · intro A B h
      exfalso
      have : (lastArg (Engine.apps (.const name []) (bvarsE ps.length))).bind pmkArgs? = none := by
        rcases Bridge.Gen.InferN.lastArg_bvarsE name ps.length with h | h <;> rw [h] <;> rfl
      simp only at h
      rw [this] at h; cases h
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · split at ht
      · split at ht
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | rfl | ht | ht
          · refine ⟨?_, GenNorm.sc_trS _, ?_⟩
            · simp only [List.all_eq_true, List.mem_map]
              rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
            · intro A B h
              obtain ⟨x, hx, hl⟩ := lastApps_mv _ (.lit (.natVal 0)) (bvarsE _) (.const (trName n) [])
              have h' : (lastArg (Engine.apps (.const (trName n) []) (mv _ ((.lit (.natVal 0)) :: bvarsE _)))).bind pmkArgs? = some (A, B) := h
              rw [hl, Option.bind_some, pmk_none_of_mem _ _ rfl x hx] at h'
              cases h'
          · refine ⟨?_, GenNorm.sc_trS _, ?_⟩
            · simp only [List.all_eq_true, List.mem_map]
              rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
            · intro A B h
              obtain ⟨x, hx, hl⟩ := lastApps_mv _ (.app Tiny.succC (.bvar _)) (bvarsE _) (.const (trName n) [])
              have h' : (lastArg (Engine.apps (.const (trName n) []) (mv _ ((.app Tiny.succC (.bvar _)) :: bvarsE _)))).bind pmkArgs? = some (A, B) := h
              rw [hl, Option.bind_some, pmk_none_of_mem _ _ rfl x hx] at h'
              cases h'
          · exact goodSc_auxEqs sig k _ _ _ _ t ht
          · exact goodSc_auxEqs sig k _ _ _ _ t ht
        · cases ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact base _ _ _ _ _ rfl
        · exact goodSc_auxEqs sig k _ _ _ _ t ht

theorem headSc_of_closed (h : Head) (h1 : h.Ts.all (sc 0) = true) (h2 : sc 0 h.B = true) : headSc h = true := by
  simp only [headSc, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun i hi => ?_, sc_mono (Nat.zero_le _) h2⟩
  have hm : h.Ts.getD i (.bvar 0) ∈ h.Ts := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  exact sc_mono (Nat.zero_le _) (List.all_eq_true.1 h1 _ hm)

theorem goodSc_allEqs (kf : Nat) (o : List (String × X × X)) : ∀ t ∈ allEqs kf o, GoodSc t := by
  intro t ht
  obtain ⟨e, _, h⟩ := List.mem_flatMap.1 ht
  exact goodSc_defEqs _ kf e t h

theorem progHeads_sc (kf : Nat) (o : List (String × X × X)) : ∀ p ∈ progHeadsF kf o, headSc p.2 = true := by
  intro p hp
  unfold progHeadsF at hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨e, _, he⟩ := List.mem_filterMap.1 hp
    cases hs : sigTy e.2.1 with
    | none => simp [hs] at he
    | some q =>
      obtain ⟨ps, res⟩ := q
      simp only [hs, Option.map_some, Option.some.injEq] at he
      subst he
      apply headSc_of_closed
      · simp only [List.all_eq_true, List.mem_map]
        rintro _ ⟨s, _, rfl⟩; exact GenNorm.sc_trS s
      · exact GenNorm.sc_trS _
  · obtain ⟨t, ht, hh⟩ := List.mem_filterMap.1 hp
    obtain ⟨h1, h2, h3⟩ := goodSc_allEqs kf o t ht
    unfold auxHead at hh
    cases hn : auxName? t.n with
    | none => simp [hn] at hh
    | some k =>
      simp only [hn, Option.bind_eq_bind, Option.bind_some] at hh
      split at hh
      · rename_i A B hAB
        cases hh
        obtain ⟨hA, hB⟩ := h3 A B hAB
        apply headSc_of_closed
        · simp only [List.all_eq_true, List.mem_append, List.mem_singleton] at h1 ⊢
          intro x hx
          rcases hx with hx | rfl
          · exact h1 x (List.mem_of_mem_take hx)
          · simp [Engine.apps, sc, hA, hB]
        · exact h2
      · cases hh
        exact headSc_of_closed _ h1 h2

end Bridge.Gen
