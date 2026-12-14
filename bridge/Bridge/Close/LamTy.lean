/- Bridge.Close.LamTy (CLOSE-B): the aux def's value `λ Ts. rhs` is typed at `∀ Ts, S` whenever `rhs : S` is
typed in the telescope's context (the fact `Thm.ok` checks). Discharges `aux_step`'s `hval`.

* `hasTy_weak`: `HasTy` weakens by closed types appended at the outer end of the context.
* `lamV_ty`: the λ-telescope rule. -/
import Bridge.Close.Step

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

section
variable {tab : Tab} {eqs : List (Expr × Expr)} {Δ : List Expr}

mutual
theorem hasTy_weak (hΔ : ∀ U ∈ Δ, EngineLam.wfk 0 U = true) :
    ∀ {Γ : List Expr} {t T : Expr}, HasTy tab eqs Γ t T → HasTy tab eqs (Γ ++ Δ) t T
  | _, _, _, .sort => .sort
  | _, _, _, .conv h hp => .conv (hasTy_weak hΔ h) hp
  | _, _, _, .bvar h => .bvar (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h)
  | _, _, _, .lit => .lit
  | _, _, _, .head htn hus hargs => .head htn hus (argsTy_weak hΔ hargs)
  | _, _, _, .lam hTy hT hS hG hb =>
    .lam (hasTy_weak hΔ hTy) hT hS
      (fun U hU => (List.mem_append.mp hU).elim (hG U) (hΔ U)) (hasTy_weak hΔ hb)
  | _, _, _, .app hf ha hS => .app (hasTy_weak hΔ hf) (hasTy_weak hΔ ha) hS
theorem argsTy_weak (hΔ : ∀ U ∈ Δ, EngineLam.wfk 0 U = true) :
    ∀ {Γ : List Expr} {ps : List Name} {us : List Level} {Ts as done : List Expr},
      ArgsTy tab eqs Γ ps us Ts as done → ArgsTy tab eqs (Γ ++ Δ) ps us Ts as done
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons ha hr => .cons (hasTy_weak hΔ ha) (argsTy_weak hΔ hr)
end
end

theorem wfk_mono : ∀ {k k' : Nat} {e : Expr}, k ≤ k' → EngineLam.wfk k e = true → EngineLam.wfk k' e = true
  | _, _, .bvar _, hk, h => by simp [EngineLam.wfk] at h ⊢; omega
  | _, _, .app f a, hk, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h ⊢; exact ⟨wfk_mono hk h.1, wfk_mono hk h.2⟩
  | _, _, .lam t b _, hk, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h ⊢; exact ⟨wfk_mono hk h.1, wfk_mono (by omega) h.2⟩
  | _, _, .forallE t b _, hk, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h ⊢; exact ⟨wfk_mono hk h.1, wfk_mono (by omega) h.2⟩
  | _, _, .proj _ _ e, hk, h => by simp only [EngineLam.wfk] at h ⊢; exact wfk_mono hk h
  | _, _, .sort _, _, h | _, _, .const _ _, _, h | _, _, .lit (.natVal _), _, h => h
  | _, _, .lit (.strVal _), _, h | _, _, .fvar _ _, _, h | _, _, .letE _ _ _, _, h => by simp [EngineLam.wfk] at h

theorem wfk_piV : ∀ (Ts : List Expr) {S : Expr}, (∀ T ∈ Ts, EngineLam.wfk 0 T = true) → EngineLam.wfk 0 S = true →
    EngineLam.wfk 0 (piV Ts S) = true
  | [], _, _, hS => hS
  | T :: Ts, S, hT, hS => by
    show (EngineLam.wfk 0 T && EngineLam.wfk 1 (piV Ts S)) = true
    rw [hT T List.mem_cons_self, wfk_mono (Nat.zero_le 1) (wfk_piV Ts (fun T h => hT T (List.mem_cons_of_mem _ h)) hS)]
    rfl

/-- **the λ-telescope rule** -/
theorem lamV_ty {tab : Tab} {eqs : List (Expr × Expr)} {b S : Expr} (hS : EngineLam.wfk 0 S = true) :
    ∀ (Ts Γ : List Expr), (∀ U ∈ Γ, EngineLam.wfk 0 U = true) → (∀ T ∈ Ts, EngineLam.wfk 0 T = true) →
      (∀ T ∈ Ts, ∃ u, HasTy tab eqs [] T (.sort u)) → HasTy tab eqs (Ts.reverse ++ Γ) b S →
      HasTy tab eqs Γ (Gen.lamV Ts b) (piV Ts S)
  | [], _, _, _, _, hb => hb
  | T :: Ts, Γ, hG, hT, hTy, hb => by
    obtain ⟨u, hu⟩ := hTy T List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    have hG' : ∀ U ∈ T :: Γ, EngineLam.wfk 0 U = true := fun U hU =>
      (List.mem_cons.mp hU).elim (fun h => h ▸ hT0) (hG U)
    have ih := lamV_ty hS Ts (T :: Γ) hG' (fun T h => hT T (List.mem_cons_of_mem _ h))
      (fun T h => hTy T (List.mem_cons_of_mem _ h)) (by simpa [List.reverse_cons, List.append_assoc] using hb)
    exact .lam (u := u) (hasTy_weak (Δ := Γ) hG hu) hT0
      (wfk_piV Ts (fun T h => hT T (List.mem_cons_of_mem _ h)) hS) hG ih

/-- `aux_step`'s `hval`, from the equation's own typing -/
theorem aux_hval {tab : Tab} {eqs : List (Expr × Expr)} (t : Thm) (hS0 : EngineLam.wfk 0 t.S = true)
    (hT : ∀ T ∈ t.Ts, EngineLam.wfk 0 T = true) (hTy : ∀ T ∈ t.Ts, ∃ u, HasTy tab eqs [] T (.sort u))
    (hr : HasTy tab eqs t.Ts.reverse t.rhs t.S) : HasTy tab eqs [] (Gen.lamV t.Ts t.rhs) (piV t.Ts t.S) :=
  lamV_ty hS0 t.Ts [] (fun _ h => by simp at h) hT hTy (by simpa using hr)

end Bridge.Close
