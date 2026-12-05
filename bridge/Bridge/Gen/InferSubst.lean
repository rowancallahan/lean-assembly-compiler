/- Bridge.Gen.InferSubst: substitution preserves inference (`inf_substB`). -/
import Bridge.Gen.InferN

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine

theorem sc_inst {ps : List Name} {us : List Level} :
    ∀ {k : Nat} {e : Expr}, sc k e = true → sc k (inst ps us e) = true
  | k, .bvar j, h => by simpa [inst, Expr.instantiateLevelParams, sc] using h
  | k, .sort u, h => by simp [inst, Expr.instantiateLevelParams, sc]
  | k, .const c ls, h => by simp [inst, Expr.instantiateLevelParams, sc]
  | k, .lit (.natVal n), h => by simp [inst, Expr.instantiateLevelParams, sc]
  | k, .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    have h1 := sc_inst (ps := ps) (us := us) h.1
    have h2 := sc_inst (ps := ps) (us := us) h.2
    simp only [inst] at h1 h2
    simp [Expr.instantiateLevelParams, sc, inst, h1, h2]
  | _, .fvar _ _, h | _, .lam _ _ _, h | _, .forallE _ _ _, h | _, .letE _ _ _, h | _, .proj _ _ _, h
  | _, .lit (.strVal _), h => by simp [sc] at h

theorem substB_closed {σ : List Expr} : ∀ {e : Expr}, sc 0 e = true → substB σ e = e
  | .bvar j, h => by simp [sc] at h
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, substB_closed h.1, substB_closed h.2]
  | .fvar _ _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _, h | .proj _ _ _, h => by simp [sc] at h

theorem getD_map_lt {σ done : List Expr} {j : Nat} (h : j < done.length) :
    (done.map (substB σ)).getD j (.bvar 0) = substB σ (done.getD j (.bvar 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp [List.getElem?_eq_getElem h]

theorem substB_comp {σ done : List Expr} :
    ∀ {X : Expr}, sc done.length X = true → substB σ (substB done X) = substB (done.map (substB σ)) X
  | .bvar j, h => by
    simp only [sc, decide_eq_true_eq] at h
    simp only [substB]; exact (getD_map_lt h).symm
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, substB_comp h.1, substB_comp h.2]
  | .fvar _ _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _, h | .proj _ _ _, h => by simp [sc] at h

theorem substB_apps {σ : List Expr} : ∀ (as : List Expr) (f : Expr),
    substB σ (apps f as) = apps (substB σ f) (as.map (substB σ))
  | [], f => rfl
  | a :: as, f => by
    simp only [apps, List.map_cons]
    rw [substB_apps as (.app f a)]; rfl

theorem chkArgs_len {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → Ts.length = as.length
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => rfl
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h
    simp [chkArgs_len k ps us Ts as (a :: done) h.2]
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h

section
variable {tab : Tab} {eqs : List (Expr × Expr)} {Γ Γ' σ : List Expr}

mutual
theorem infer_subst
    (htab : ∀ n h, tab n = some h → (∀ i T, h.Ts[i]? = some T → sc i T = true) ∧ sc h.Ts.length h.B = true)
    (heqs : ∀ p ∈ eqs, sc 0 p.1 = true ∧ sc 0 p.2 = true)
    (hΓ' : ∀ T ∈ Γ', sc 0 T = true)
    (hσ : ∀ i T, Γ'[i]? = some T → Inf tab eqs Γ (σ.getD i (.bvar 0)) T) :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ' k e = some T → Inf tab eqs Γ (substB σ e) (substB σ T)
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h
    split at h
    · rename_i i
      have hc := hΓ' T (List.mem_of_getElem? h)
      rw [substB_closed hc]
      exact hσ i T h
    · cases h; exact .of (k := 1) (by simp [infer, substB])
    · cases h
      exact .of (k := 1) (by simp [infer, substB, Tiny.natC])
    · rename_i hb hl
      split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            cases h
            have he := spine_apps e
            rw [hsp] at he
            subst he
            obtain ⟨hT1, hB⟩ := htab n hd htn
            have hlen := chkArgs_len _ _ _ _ _ _ hc.2
            have hch := chkArgs_subst htab heqs hΓ' hσ k hd.ps us hd.Ts as [] hc.2
              (by intro j T hj; simpa using hT1 j T hj)
            rw [substB_apps]
            refine inf_apps htn hc.1 hch ?_
            rw [substB_comp (by simpa [hlen] using sc_inst (ps := hd.ps) (us := us) hB)]
            simp [List.map_reverse]
          · cases h
        · cases h
      · cases h
theorem chkArgs_subst
    (htab : ∀ n h, tab n = some h → (∀ i T, h.Ts[i]? = some T → sc i T = true) ∧ sc h.Ts.length h.B = true)
    (heqs : ∀ p ∈ eqs, sc 0 p.1 = true ∧ sc 0 p.2 = true)
    (hΓ' : ∀ T ∈ Γ', sc 0 T = true)
    (hσ : ∀ i T, Γ'[i]? = some T → Inf tab eqs Γ (σ.getD i (.bvar 0)) T) :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ' k ps us Ts as done = true →
    (∀ j T, Ts[j]? = some T → sc (done.length + j) T = true) →
    Chk tab eqs Γ ps us Ts (as.map (substB σ)) (done.map (substB σ))
  | 0, _, _, _, _, _, h, _ => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _, _ => chk_nil
  | k + 1, ps, us, T :: Ts, a :: as, done, h, hs => by
    simp only [chkArgs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hT0 : sc done.length (inst ps us T) = true := by
      simpa using sc_inst (ps := ps) (us := us) (hs 0 T rfl)
    have hrest := chkArgs_subst htab heqs hΓ' hσ k ps us Ts as (a :: done) h2 (by
      intro j U hj
      have := hs (j + 1) U (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    simp only [List.map_cons] at hrest ⊢
    split at h1
    · rename_i Ta hTa
      have ha := infer_subst htab heqs hΓ' hσ k a Ta hTa
      refine chk_consB ha ?_ hrest
      have hcomp := substB_comp (σ := σ) hT0
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h1 ⊢
      rcases h1 with h1 | h1
      · left; rw [← hcomp, h1]
      · right
        have hc := heqs _ h1
        rw [← hcomp, substB_closed hc.1, substB_closed hc.2]
        exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h, _ | _ + 1, _, _, _ :: _, [], _, h, _ => by simp [chkArgs] at h
end

theorem inf_substB
    (htab : ∀ n h, tab n = some h → (∀ i T, h.Ts[i]? = some T → sc i T = true) ∧ sc h.Ts.length h.B = true)
    (heqs : ∀ p ∈ eqs, sc 0 p.1 = true ∧ sc 0 p.2 = true)
    (hΓ' : ∀ T ∈ Γ', sc 0 T = true)
    (hσ : ∀ i T, Γ'[i]? = some T → Inf tab eqs Γ (σ.getD i (.bvar 0)) T) :
    ∀ {e T : Expr}, Inf tab eqs Γ' e T → Inf tab eqs Γ (substB σ e) (substB σ T) := by
  intro e T ⟨K0, h⟩
  exact infer_subst htab heqs hΓ' hσ K0 e T (h K0 (Nat.le_refl K0))
end

end Bridge.Gen.InferN
