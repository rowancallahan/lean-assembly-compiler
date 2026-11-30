/- Bridge.Close.AvoidRhs (PROGCK-ALT-C): every aux equation of `auxEqs` has a normal-form right side at a
position strictly inside the node range, of a subterm (constants included) of the source. -/
import Bridge.Close.Avoid
import Bridge.GenNames

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

private theorem rhs_lift {t : Thm} {d : Name} {i i' : Nat} {x' x : X}
    (h : ∃ q Γ' y, t.rhs = N d q Γ' y ∧ i' < q ∧ q + size y ≤ i' + size x' ∧
      ∀ L : Name → Bool, avoidX L x' = true → avoidX L y = true)
    (h1 : i ≤ i') (h2 : i' + size x' ≤ i + size x) (h3 : ∀ L : Name → Bool, avoidX L x = true → avoidX L x' = true) :
    ∃ q Γ' y, t.rhs = N d q Γ' y ∧ i < q ∧ q + size y ≤ i + size x ∧
      ∀ L : Name → Bool, avoidX L x = true → avoidX L y = true := by
  obtain ⟨q, Γ', y, e, a, b, c⟩ := h
  exact ⟨q, Γ', y, e, by omega, by omega, fun L hL => c L (h3 L hL)⟩

theorem auxEqs_rhs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, auxNameOf? t.n ≠ none →
      ∃ q Γ' y, t.rhs = N d q Γ' y ∧ i < q ∧ q + size y ≤ i + size x ∧
        ∀ L : Name → Bool, avoidX L x = true → avoidX L y = true := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu hn
    simp only [auxEqs] at hu
    split at hu
    · rename_i sv hv
      split at hu
      · rename_i sb hb
        rcases List.mem_append.1 hu with m | m
        · exact rhs_lift (ihv u m hn) (by omega) (by simp [size]; omega)
            (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
        · rcases List.mem_cons.1 m with rfl | m
          · exact ⟨_, _, b, rfl, by omega, by simp [size]; omega,
              fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2⟩
          · exact rhs_lift (ihb sv u m hn) (by omega) (by simp [size]; omega)
              (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2)
      · simp only [List.append_nil] at hu
        exact rhs_lift (ihv u hu hn) (by omega) (by simp [size]; omega)
          (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
    · simp only [List.append_nil] at hu
      exact rhs_lift (ihv u hu hn) (by omega) (by simp [size]; omega)
        (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro u hu hn
    simp only [auxEqs] at hu
    split at hu
    · rename_i l r hv
      split at hu
      · rename_i sb hb
        rcases List.mem_append.1 hu with m | m
        · exact rhs_lift (ihv u m hn) (by omega) (by simp [size]; omega)
            (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
        · rcases List.mem_cons.1 m with rfl | m
          · exact ⟨_, _, body, rfl, by simp [casesBodyPos]; omega, by simp [casesBodyPos, size]; omega,
              fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2.2.2⟩
          · exact rhs_lift (ihb l r u m hn) (by simp [casesBodyPos]; omega) (by simp [casesBodyPos, size]; omega)
              (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2.2.2)
      · simp only [List.append_nil] at hu
        exact rhs_lift (ihv u hu hn) (by omega) (by simp [size]; omega)
          (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
    · simp only [List.append_nil] at hu
      exact rhs_lift (ihv u hu hn) (by omega) (by simp [size]; omega)
        (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
  | case3 i Γ ls T c dd t f ihc ihd iht ihf =>
    intro u hu hn
    simp only [auxEqs] at hu
    split at hu
    · rename_i s hs
      rcases List.mem_append.1 hu with m | m
      · rcases List.mem_append.1 m with m | m
        · exact rhs_lift (ihc u m hn) (by omega) (by simp [size]; omega)
            (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.1.1.2)
        · exact rhs_lift (ihd u m hn) (by omega) (by simp [size]; omega)
            (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.1.2)
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, _, t, rfl, by omega, by simp [size]; omega,
          fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, _, f, rfl, by omega, by simp [size]; omega,
          fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2⟩
      rcases List.mem_append.1 m with m | m
      · rcases List.mem_append.1 m with m | m
        · exfalso; apply hn
          simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact auxName_str (shN_ne_eq s)
        · exact rhs_lift (iht u m hn) (by omega) (by simp [size]; omega)
            (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.2)
      · exact rhs_lift (ihf u m hn) (by omega) (by simp [size]; omega)
          (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2)
    · simp only [List.append_nil] at hu
      rcases List.mem_append.1 hu with m | m
      · exact rhs_lift (ihc u m hn) (by omega) (by simp [size]; omega)
          (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.1.1.2)
      · exact rhs_lift (ihd u m hn) (by omega) (by simp [size]; omega)
          (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1.1.2)
  | case4 i Γ f a h1 h2 ihf iha =>
    intro u hu hn
    rw [auxEqs.eq_4 _ _ _ _ _ _ _ h1 h2] at hu
    rcases List.mem_append.1 hu with m | m
    · exact rhs_lift (ihf u m hn) (by omega) (by simp [size]; omega)
        (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.1)
    · exact rhs_lift (iha u m hn) (by omega) (by simp [size]; omega)
        (fun L hL => by simp only [avoidX, Bool.and_eq_true] at hL; exact hL.2)
  | case5 t i Γ h1 h2 h3 h4 =>
    intro u hu hn
    simp [auxEqs] at hu
