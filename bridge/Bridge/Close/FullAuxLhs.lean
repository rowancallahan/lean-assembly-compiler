import Bridge.Gen.AuxTab

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

def AuxLhs (t : Thm) : Prop := ∀ k, auxNameOf? t.n = some k → (lastArg t.lhs).bind pmkArgs? = none →
  t.lhs = Engine.apps (.const k []) (bvarsE t.Ts.length)

theorem auxLhs_auxThm (k : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : AuxLhs (auxThm k Ts S rhs) := by
  intro n hn _
  have hk : n = k := by
    have hn' : auxNameOf? (k.str "eq") = some n := hn
    unfold auxNameOf? at hn'
    split at hn'
    · split at hn'
      · rename_i hh _; cases hn'; exact (Name.str.inj hh).1.symm
      · cases hn'
    · cases hn'
  subst hk
  show Engine.apps (.const n []) (bvarsE Ts.length) = Engine.apps (.const n []) (bvarsE (Ts.map trS).reverse.length)
  simp

theorem auxLhs_cases (d : Name) (i : Nat) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    AuxLhs (casesThm (kname d i) Γ l r S rhs) := by
  intro n _ h
  exfalso
  revert h
  show ¬ (lastArg (Engine.apps (.const (kname d i) []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind pmkArgs? = none
  suffices ∀ (g : Expr) (L : List Expr), (lastArg (Engine.apps g (L ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind pmkArgs? ≠ none from this _ _
  intro g L
  induction L generalizing g with
  | nil => intro h; simp [Engine.apps, lastArg, pmkC, pmkArgs?, NanoDen.nm2] at h
  | cons x L ih => exact ih (.app g x)

theorem auxLhs_ite (s : Sh) : ∀ t ∈ iteThms s, AuxLhs t := by
  intro t ht n hn
  have : AN (iteThms s) = [] := AN_iteThms s
  have hm : n ∈ AN (iteThms s) := List.mem_filterMap.2 ⟨t, ht, hn⟩
  rw [this] at hm; cases hm

theorem auxLhs_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, AuxLhs t := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact auxLhs_auxThm _ _ _ _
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
          · exact auxLhs_cases _ _ _ _ _ _ _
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
        · subst h; exact auxLhs_auxThm _ _ _ _
        · subst h; exact auxLhs_auxThm _ _ _ _
        · exact auxLhs_ite _ u h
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

theorem auxLhs_defEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hA : isAuxName (trName e.1) = false) : ∀ t ∈ defEqs sig k e, AuxLhs t := by
  obtain ⟨n, ty, val⟩ := e
  intro t ht
  unfold defEqs at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · split at ht
      · split at ht
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, or_assoc] at ht
          rcases ht with rfl | rfl | ht | ht
          · intro m hm; simp [auxNameOf?, auxName_str] at hm
          · intro m hm; simp [auxNameOf?, auxName_str] at hm
          · exact auxLhs_auxEqs sig k _ _ _ _ t ht
          · exact auxLhs_auxEqs sig k _ _ _ _ t ht
        · cases ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · intro m hm; simp [auxName_notAux hA] at hm
        · exact auxLhs_auxEqs sig k _ _ _ _ t ht


end Bridge.Gen
