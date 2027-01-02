/- Bridge.Real.EngineLam: binders for the engine (DENOTES_GENERAL.md §2, "the λ piece").

* from `Real/Scope.lean`: `wfk k e` (every free bound variable of `e` is `< k`; no `let`, `fvar`, string literal),
  `substD as d e` (substitute closed terms for the free variables at depth `≥ d`, under binders), `den_move` (a
  scoped term denotes the same under environments agreeing below its scope);
* `den_substD`: substitution commutes with denotation;
* `beta_den`: if the redex `(λ x : T. b) a` denotes `X` and `a` lies in `⟦T⟧`, then `b[a]` denotes `X`. -/
import Bridge.Real.Engine2
import Bridge.Real.Scope

namespace Bridge.Real.EngineLam
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine

universe w
variable {V : Type w} [SetTheory V]

section
variable {cval : Name → (LevelParam → Nat) → V} {env : Env} {φ : LevelParam → Nat}

/-- **substitution commutes with denotation**: the variables `≥ d` read the closed substituends' values -/
theorem den_substD {as : List Expr} :
    ∀ {e : Expr} {d : Nat} {ρ ρ' : BVarIdx → V} {Y : V}, wfk (d + as.length) e = true →
    (∀ i < d, ρ i = ρ' i) → (∀ j a, as[j]? = some a → ∀ ρ'', Denotes cval env φ ρ'' a (ρ (d + j))) →
    Denotes cval env φ ρ e Y → Denotes cval env φ ρ' (substD as d e) Y
  | .bvar j, d, ρ, ρ', _, hw, he, ha, h => by
    cases h
    simp only [wfk, decide_eq_true_eq] at hw
    by_cases hj : j < d
    · simp only [substD, hj, ite_true]; rw [he j hj]; exact .bvar
    · simp only [substD, hj, ite_false]
      have hl : j - d < as.length := by omega
      have hget : as[j - d]? = some (as[j - d]'hl) := List.getElem?_eq_getElem hl
      have := ha (j - d) _ hget ρ'
      rw [show d + (j - d) = j by omega] at this
      rw [List.getD_eq_getElem?_getD, hget]; exact this
  | .sort _, _, _, _, _, _, _, _, h => by cases h; exact .sort
  | .const _ _, _, _, _, _, _, _, _, h => by cases h with | const hf hl => exact .const hf hl
  | .lit (.natVal n), _, _, _, _, _, _, _, h => den_move (k := 0) rfl (fun _ h => absurd h (Nat.not_lt_zero _)) h
  | .app f a, d, ρ, ρ', _, hw, he, ha, h => by
    simp only [wfk, Bool.and_eq_true] at hw
    cases h with
    | app hf hx => exact .app (den_substD hw.1 he ha hf) (den_substD hw.2 he ha hx)
  | .lam t b, d, ρ, ρ', _, hw, he, ha, h => by
    simp only [wfk, Bool.and_eq_true] at hw
    cases h with
    | lam hA hF =>
      refine .lam (den_substD hw.1 he ha hA) (fun x hx => den_substD (d := d + 1) (by
        rw [Nat.add_right_comm]; exact hw.2) ?_ ?_ (hF x hx))
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => exact he i (by omega)
      · intro j a hj ρ''
        rw [show d + 1 + j = (d + j) + 1 by omega]; exact ha j a hj ρ''
  | .forallE t b, d, ρ, ρ', _, hw, he, ha, h => by
    simp only [wfk, Bool.and_eq_true] at hw
    cases h with
    | pi hA hB =>
      refine .pi (den_substD hw.1 he ha hA) (fun x hx => den_substD (d := d + 1) (by
        rw [Nat.add_right_comm]; exact hw.2) ?_ ?_ (hB x hx))
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => exact he i (by omega)
      · intro j a hj ρ''
        rw [show d + 1 + j = (d + j) + 1 by omega]; exact ha j a hj ρ''
  | .proj s i e, d, ρ, ρ', _, hw, he, ha, h => by
    simp only [wfk] at hw
    cases h with
    | proj h => exact .proj (den_substD hw he ha h)
  | .lit (.strVal _), _, _, _, _, hw, _, _, _ => by simp [wfk] at hw
  | .fvar _ _, _, _, _, _, hw, _, _, _ => by simp [wfk] at hw
  | .letE _ _ _, _, _, _, _, hw, _, _, _ => by simp [wfk] at hw

/-- **β**: a redex whose argument lies in the binder's domain denotes what the body does at the argument's value -/
theorem beta_den {ρ : BVarIdx → V} {T b a : Expr} {X Xa AT : V}
    (hb : wfk 1 b = true) (ha0 : wfk 0 a = true)
    (h : Denotes cval env φ ρ (.app (.lam T b) a) X) (hT : Denotes cval env φ ρ T AT)
    (ha : Denotes cval env φ ρ a Xa) (hm : Xa ∈ˢ AT) :
    Denotes cval env φ ρ (substD [a] 0 b) X := by
  cases h with
  | app hf hx =>
    obtain rfl := Denotes_functional ha hx
    cases hf with
    | lam hA hF =>
      obtain rfl := Denotes_functional hT hA
      rw [app_lamV hm]
      refine den_substD (as := [a]) (d := 0) (by simpa using hb) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ (hF Xa hm)
      intro j a' hj ρ''
      cases j with
      | zero =>
        simp at hj; subst hj
        exact den_move (k := 0) ha0 (fun _ h => absurd h (Nat.not_lt_zero _)) ha
      | succ j => simp at hj
end

end Bridge.Real.EngineLam
