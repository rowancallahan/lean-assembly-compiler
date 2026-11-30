import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem thmRK_aux {t t' : Thm} {k : Name} {h : ReducibilityHint} (e : thmRK t = some (.aux t' k h)) :
    t' = t ∧ Gen.auxName? t.n = some k ∧ (Gen.lastArg t.lhs).bind Gen.pmkArgs? = none := by
  unfold thmRK at e
  rcases hn : Gen.auxName? t.n with _ | k0
  · rw [hn] at e; simp at e
  · rw [hn] at e
    rcases hp : (Gen.lastArg t.lhs).bind Gen.pmkArgs? with _ | p
    · rw [hp] at e
      simp at e
      obtain ⟨h1, h2, _⟩ := e
      exact ⟨h1.symm, by rw [h2], rfl⟩
    · obtain ⟨A, B⟩ := p
      rw [hp] at e; simp at e

theorem lastArg_apps_snoc (c : Expr) (l : List Expr) (x : Expr) :
    Gen.lastArg (Engine.apps c (l ++ [x])) = some x := by
  induction l generalizing c with
  | nil => simp [Engine.apps, Gen.lastArg]
  | cons a l ih => simpa [Engine.apps] using ih (.app c a)

theorem thmRK_cases (k : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr) (hk : GenNorm.isAuxName k = true) :
    thmRK (casesThm k Γ l r S rhs) = some (.cs ((Γ.map trS).reverse) (trS l) (trS r) (trS S) rhs (inhE (trS l)) (inhE (trS r)) k (k.str "eq") (.regular 1)) := by
  have h1 : Gen.auxName? ((casesThm k Γ l r S rhs).n) = some k := by
    simp [casesThm, Gen.auxName?, auxNameOf?, hk]
  have h2 : (Gen.lastArg (casesThm k Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
    simp only [casesThm, pmkC]
    rw [lastArg_apps_snoc]
    simp [Option.bind, Gen.pmkArgs?, Engine.apps, nm2]
  have h3 : ((casesThm k Γ l r S rhs).Ts).take (((casesThm k Γ l r S rhs).Ts).length - 2) = (Γ.map trS).reverse := by
    simp [casesThm, List.map_cons, List.reverse_cons]
  unfold thmRK
  rw [h1]; simp only []
  rw [h2]; simp only []
  rw [h3]
  rfl

theorem thmRK_cases_fields {t : Thm} {envTs : List Expr} {A B S rhs a0 b0 : Expr} {k n : Name} {h : ReducibilityHint}
    {k' : Name} {Γ : List Sh} {l r : Sh} {S' : Sh} {rhs' : Expr}
    (hk : GenNorm.isAuxName k' = true)
    (e : thmRK t = some (.cs envTs A B S rhs a0 b0 k n h)) (ht : t = casesThm k' Γ l r S' rhs') :
    envTs ++ [A, B] = t.Ts ∧ S = t.S ∧ rhs = t.rhs ∧ n = t.n := by
  subst ht
  rw [thmRK_cases k' Γ l r S' rhs' hk] at e
  simp only [Option.some.injEq, RK.cs.injEq] at e
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, h8, -⟩ := e
  subst h1 h2 h3 h4 h5 h8
  simp [casesThm]
