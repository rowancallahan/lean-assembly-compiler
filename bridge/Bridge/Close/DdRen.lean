import Bridge.Close.Rename
import Bridge.Gen.RenProg
namespace Bridge.Close
open ExprSpec

theorem ddShapeB_ren {D : List String} (hD : ∀ n ∈ D, ExprSpec.reserved n = false) :
    ∀ c dd : X, ddShapeB c dd = true → ddShapeB (renX D c) (renX D dd) = true := by
  intro c dd h
  unfold ddShapeB at h
  split at h
  · rename_i ls a1 a2 a b dn a' b'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hdn, ha⟩, hb⟩ := h
    have hdn' : dn = "UInt64.decLt" ∨ dn = "Nat.decLt" := by simpa using hdn
    have hr : renN D dn = dn := by
      rcases hdn' with rfl | rfl <;> exact renN_res hD (by decide)
    have e : renN D "LT.lt" = "LT.lt" := renN_res hD (by decide)
    subst ha hb
    simp [renX, hr, e, ddShapeB, renX_dropHead, hdn']
  · rename_i ls a1 q tt q' tt'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hq, ht⟩ := h
    have e : renN D "Eq" = "Eq" := renN_res hD (by decide)
    have e2 : renN D "instDecidableEqBool" = "instDecidableEqBool" := renN_res hD (by decide)
    simp only [renX, e, e2, ddShapeB, hq, ht]
    simp
  · simp at h

theorem ite_inv {D : List String} {f : X} {ls : List Nat} {T c dd t : X}
    (h : renX D f = ((((X.c "ite" ls).app T).app c).app dd).app t) :
    ∃ T0 c0 dd0 t0, f = ((((X.c "ite" ls).app T0).app c0).app dd0).app t0 := by
  obtain ⟨f1, t0, rfl, h1, _⟩ := renX_eq_app h
  obtain ⟨f2, dd0, rfl, h2, _⟩ := renX_eq_app h1
  obtain ⟨f3, c0, rfl, h3, _⟩ := renX_eq_app h2
  obtain ⟨f4, T0, rfl, h4, _⟩ := renX_eq_app h3
  obtain ⟨n, rfl, h5⟩ := renX_eq_c h4
  have := renN_eq_of (D := D) (n := n) (s := "ite") (by decide) h5
  subst this
  exact ⟨T0, c0, dd0, t0, rfl⟩

theorem ddAllB_ren {D : List String} (hD : ∀ n ∈ D, ExprSpec.reserved n = false) :
    ∀ x : ExprSpec.X, ExprSpec.ddAllB x = true → ExprSpec.ddAllB (renX D x) = true
  | .bv i, _ => by simp [renX, ddAllB]
  | .nat n, _ => by simp [renX, ddAllB]
  | .c n ls, _ => by simp [renX, ddAllB]
  | .pi t b, _ => by simp [renX, ddAllB]
  | .lam t b, h => by simp only [renX, ddAllB] at h ⊢; exact ddAllB_ren hD b h
  | .lt nd t v b, h => by
    simp only [renX, ddAllB, Bool.and_eq_true] at h ⊢
    exact ⟨ddAllB_ren hD v h.1, ddAllB_ren hD b h.2⟩
  | .app f a, h => by
    by_cases hp : ∃ ls T c dd t, f = ((((X.c "ite" ls).app T).app c).app dd).app t
    · obtain ⟨ls, T, c, dd, t, rfl⟩ := hp
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := by
        rw [ddAllB.eq_1] at h
        simpa only [Bool.and_eq_true] using h
      have e : renN D "ite" = "ite" := renN_res hD (by decide)
      simp only [renX, e]
      rw [ddAllB.eq_1]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨ddShapeB_ren hD c dd h1, ddAllB_ren hD T h2⟩, ddAllB_ren hD c h3⟩, ddAllB_ren hD dd h4⟩,
        ddAllB_ren hD t h5⟩, ddAllB_ren hD a h6⟩
    · rw [ddAllB.eq_2 _ _ (fun ls T c dd t hh => hp ⟨ls, T, c, dd, t, hh⟩)] at h
      simp only [Bool.and_eq_true] at h
      simp only [renX]
      rw [ddAllB.eq_2]
      · simp only [Bool.and_eq_true]
        exact ⟨ddAllB_ren hD f h.1, ddAllB_ren hD a h.2⟩
      · intro ls T c dd t hh
        obtain ⟨T0, c0, dd0, t0, hf⟩ := ite_inv hh
        exact hp ⟨ls, T0, c0, dd0, t0, hf⟩

end Bridge.Close
