import Bridge.Gen.AuxTab

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

def AuxForm (t : Thm) : Prop := ∀ k, auxNameOf? t.n = some k →
  (∃ Ts S rhs, t = auxThm k Ts S rhs) ∨ (∃ Γ l r S rhs, t = casesThm k Γ l r S rhs)

theorem auxNameOf_eq_inv {k' k : Name} (hn : auxNameOf? (k'.str "eq") = some k) : k = k' := by
  unfold auxNameOf? at hn
  split at hn
  · split at hn
    · rename_i hh _; cases hn; exact (Name.str.inj hh).1.symm
    · cases hn
  · cases hn

theorem auxForm_auxThm (k : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : AuxForm (auxThm k Ts S rhs) := by
  intro n hn
  have hk : n = k := auxNameOf_eq_inv hn
  subst hk
  exact Or.inl ⟨Ts, S, rhs, rfl⟩

theorem auxForm_cases (d : Name) (i : Nat) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    AuxForm (casesThm (kname d i) Γ l r S rhs) := by
  intro n hn
  have hk : n = kname d i := auxNameOf_eq_inv hn
  subst hk
  exact Or.inr ⟨Γ, l, r, S, rhs, rfl⟩

theorem auxForm_ite (s : Sh) : ∀ t ∈ iteThms s, AuxForm t := by
  intro t ht n hn
  have : AN (iteThms s) = [] := AN_iteThms s
  have hm : n ∈ AN (iteThms s) := List.mem_filterMap.2 ⟨t, ht, hn⟩
  rw [this] at hm; cases hm

theorem auxForm_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, AuxForm t := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact auxForm_auxThm _ _ _ _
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
          · exact auxForm_cases _ _ _ _ _ _ _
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
        · subst h; exact auxForm_auxThm _ _ _ _
        · subst h; exact auxForm_auxThm _ _ _ _
        · exact auxForm_ite _ u h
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

theorem auxForm_defEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hA : isAuxName (trName e.1) = false) : ∀ t ∈ defEqs sig k e, AuxForm t := by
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
          · exact auxForm_auxEqs sig k _ _ _ _ t ht
          · exact auxForm_auxEqs sig k _ _ _ _ t ht
        · cases ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · intro m hm; simp [auxName_notAux hA] at hm
        · exact auxForm_auxEqs sig k _ _ _ _ t ht

theorem AuxForm.u {t : Thm} (h : (∃ Ts S rhs, t = auxThm k Ts S rhs) ∨ (∃ Γ l r S rhs, t = casesThm k Γ l r S rhs)) :
    t.u = AddOne.L1 := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

theorem AuxForm.Ts {t : Thm} (h : (∃ Ts S rhs, t = auxThm k Ts S rhs) ∨ (∃ Γ l r S rhs, t = casesThm k Γ l r S rhs)) :
    ∀ T ∈ t.Ts, ∃ s, T = trS s := by
  intro T hT
  rcases h with ⟨Ts, _, _, rfl⟩ | ⟨Γ, l, r, _, _, rfl⟩
  · simp only [auxThm, List.mem_reverse, List.mem_map] at hT
    obtain ⟨s, _, rfl⟩ := hT; exact ⟨s, rfl⟩
  · simp only [casesThm, List.mem_reverse, List.mem_map] at hT
    obtain ⟨s, _, rfl⟩ := hT; exact ⟨s, rfl⟩

theorem AuxForm.S {t : Thm} (h : (∃ Ts S rhs, t = auxThm k Ts S rhs) ∨ (∃ Γ l r S rhs, t = casesThm k Γ l r S rhs)) :
    ∃ s, t.S = trS s := by
  rcases h with ⟨_, S, _, rfl⟩ | ⟨_, _, _, S, _, rfl⟩ <;> exact ⟨S, rfl⟩

end Bridge.Gen
