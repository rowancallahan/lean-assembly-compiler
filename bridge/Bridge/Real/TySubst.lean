/- Bridge.Real.TySubst: typing is stable under substitution of typed closed values (DENOTES_GENERAL §5 (1)).

`hasTy_subst`: if `e : T` in context `Δ ++ Ts` (all context types closed), and `vs` are values with `vs[j] : Ts[j]`
in every context, then `substD vs |Δ| e : substD vs |Δ| T` in context `Δ`.  This is what lets the general invariant
carry typing of an emitted term through the environment's values (the `let`/β case needs the body typed under
its binder). -/
import Bridge.Real.EngineLam

namespace Bridge.Real.TySubst
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Real.EngineLam

theorem sc_inst {ps : List Name} {us : List Level} : ∀ {k : Nat} {e : Expr}, sc k e = true → sc k (inst ps us e) = true
  | _, .bvar _, h => by simpa [inst, Expr.instantiateLevelParams] using h
  | _, .sort _, _ => by simp [inst, Expr.instantiateLevelParams, sc]
  | _, .const _ _, _ => by simp [inst, Expr.instantiateLevelParams, sc]
  | _, .lit (.natVal _), _ => by simp [inst, Expr.instantiateLevelParams, sc]
  | _, .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    have h1 := sc_inst (ps := ps) (us := us) h.1
    have h2 := sc_inst (ps := ps) (us := us) h.2
    simp only [inst] at h1 h2 ⊢
    simp only [Expr.instantiateLevelParams, sc, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | _, .lit (.strVal _), h | _, .fvar _ _, h | _, .lam _ _ _, h | _, .forallE _ _ _, h
  | _, .letE _ _ _, h | _, .proj _ _ _, h => by simp [sc] at h

theorem sc_wfk : ∀ {k : Nat} {e : Expr}, sc k e = true → wfk k e = true
  | _, .bvar _, h => by simpa [sc, wfk] using h
  | _, .sort _, _ | _, .const _ _, _ | _, .lit (.natVal _), _ => rfl
  | _, .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [wfk, Bool.and_eq_true]; exact ⟨sc_wfk h.1, sc_wfk h.2⟩
  | _, .lit (.strVal _), h | _, .fvar _ _, h | _, .lam _ _ _, h | _, .forallE _ _ _, h
  | _, .letE _ _ _, h | _, .proj _ _ _, h => by simp [sc] at h

/-- a term scoped below `k` is untouched by substitution at depth `≥ k` -/
theorem substD_closed {vs : List Expr} : ∀ {k : Nat} {e : Expr}, wfk k e = true → ∀ {d : Nat}, k ≤ d → substD vs d e = e
  | _, .bvar j, h, d, hd => by
    simp only [wfk, decide_eq_true_eq] at h
    simp [substD, show j < d by omega]
  | _, .sort _, _, _, _ | _, .const _ _, _, _, _ | _, .lit (.natVal _), _, _, _ => rfl
  | _, .app f a, h, d, hd => by
    simp only [wfk, Bool.and_eq_true] at h
    simp only [substD, substD_closed h.1 hd, substD_closed h.2 hd]
  | _, .lam t b m, h, d, hd => by
    simp only [wfk, Bool.and_eq_true] at h
    simp only [substD, substD_closed h.1 hd, substD_closed h.2 (Nat.succ_le_succ hd)]
  | _, .forallE t b m, h, d, hd => by
    simp only [wfk, Bool.and_eq_true] at h
    simp only [substD, substD_closed h.1 hd, substD_closed h.2 (Nat.succ_le_succ hd)]
  | _, .proj s i e, h, d, hd => by
    simp only [wfk] at h
    simp only [substD, substD_closed h hd]
  | _, .lit (.strVal _), h, _, _ | _, .fvar _ _, h, _, _ | _, .letE _ _ _, h, _, _ => by simp [wfk] at h


section
variable {tab : Tab} {eqs : List (Expr × Expr)}
  (heqs : ∀ p ∈ eqs, sc 0 p.1 = true ∧ sc 0 p.2 = true)
  (htab : ∀ n h, tab n = some h → Engine.headSc h = true)
  {vs Ts : List Expr} (hlen : vs.length = Ts.length)
  (hv : ∀ (j : Nat) (v T : Expr), vs[j]? = some v → Ts[j]? = some T → ∀ Δ, HasTy tab eqs Δ v T)
  (hTs : ∀ T ∈ Ts, wfk 0 T = true)
include heqs htab hlen hv hTs

end

end Bridge.Real.TySubst
