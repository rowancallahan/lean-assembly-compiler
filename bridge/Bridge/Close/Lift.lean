/- Bridge.Close.Lift (CLOSE-B): the denotation of `Gen.liftE 1 c e` (the generator lifts a casesOn aux's rhs past
the pair binder): it is `e`'s denotation, with the inserted slot ignored. -/
import Bridge.Close.PCases

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- `ρ` with `x` inserted at index `c` -/
def insAt (c : Nat) (x : V) (ρ : BVarIdx → V) : BVarIdx → V :=
  fun i => if i < c then ρ i else if i = c then x else ρ (i - 1)

omit [SetTheory V] in
theorem push_insAt (c : Nat) (x y : V) (ρ : BVarIdx → V) :
    push y (insAt c x ρ) = insAt (c + 1) x (push y ρ) := by
  funext i
  cases i with
  | zero => simp [push, insAt]
  | succ i =>
    simp only [push, insAt]
    by_cases h1 : i < c
    · simp [h1]
    · by_cases h2 : i = c
      · subst h2; simp
      · have h3 : ¬ i + 1 < c + 1 := by omega
        have h4 : i + 1 ≠ c + 1 := by omega
        simp only [h1, h2, h3, h4, ite_false]
        cases i with
        | zero => omega
        | succ j => simp

/-- terms the lift lemma covers: no projection, `let`, free variable or string literal -/
def lf : Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit (.natVal _) => true
  | .app f a => lf f && lf a
  | .lam t b _ | .forallE t b _ => lf t && lf b
  | _ => false

theorem lit_move {cval : Name → (LevelParam → Nat) → V} {env : Env} {φ : LevelParam → Nat} :
    ∀ (n : Nat) {ρ ρ' : BVarIdx → V} {Y : V}, Denotes cval env φ ρ (.lit (.natVal n)) Y →
      Denotes cval env φ ρ' (.lit (.natVal n)) Y
  | 0, _, _, _, h => by
    cases h with | natLit h => exact .natLit (by cases h with | const hf hl => exact .const hf hl)
  | k + 1, _, _, _, h => by
    cases h with
    | natLit h =>
      refine .natLit ?_
      cases h with
      | app hf ha => cases hf with | const hf hl => exact .app (.const hf hl) (lit_move k ha)

theorem den_liftE {cval : Name → (LevelParam → Nat) → V} {env : Env} {φ : LevelParam → Nat} :
    ∀ {e : Expr} {c : Nat} {ρ : BVarIdx → V} {x Y : V}, lf e = true →
      Denotes cval env φ ρ e Y → Denotes cval env φ (insAt c x ρ) (Gen.liftE 1 c e) Y
  | .bvar i, c, ρ, x, Y, _, h => by
    cases h
    simp only [Gen.liftE]
    by_cases hi : i < c
    · have := Denotes.bvar (cval := cval) (env := env) (φ := φ) (ρ := insAt c x ρ) (i := i)
      simpa [insAt, hi] using this
    · have := Denotes.bvar (cval := cval) (env := env) (φ := φ) (ρ := insAt c x ρ) (i := i + 1)
      have h1 : ¬ i + 1 < c := by omega
      have h2 : i + 1 ≠ c := by omega
      simpa [insAt, hi, h1, h2] using this
  | .sort _, _, _, _, _, _, h => by cases h; exact .sort
  | .const _ _, _, _, _, _, _, h => by cases h with | const hf hl => exact .const hf hl
  | .lit (.natVal n), _, _, _, _, _, h => by
    simp only [Gen.liftE]
    exact lit_move n h
  | .app f a, c, ρ, x, Y, hl, h => by
    simp only [lf, Bool.and_eq_true] at hl
    cases h with
    | app hf ha => exact .app (den_liftE hl.1 hf) (den_liftE hl.2 ha)
  | .lam t b m, c, ρ, x, Y, hl, h => by
    simp only [lf, Bool.and_eq_true] at hl
    cases h with
    | lam hA hF hP =>
      refine .lam (den_liftE hl.1 hA) (fun y hy => ?_) hP
      rw [push_insAt]; exact den_liftE hl.2 (hF y hy)
  | .forallE t b m, c, ρ, x, Y, hl, h => by
    simp only [lf, Bool.and_eq_true] at hl
    cases h with
    | pi hA hB hP =>
      refine .pi (den_liftE hl.1 hA) (fun y hy => ?_) hP
      rw [push_insAt]; exact den_liftE hl.2 (hB y hy)
  | .lit (.strVal _), _, _, _, _, hl, _ | .fvar _ _, _, _, _, _, hl, _ | .letE _ _ _, _, _, _, _, hl, _
  | .proj _ _ _, _, _, _, _, hl, _ => by simp [lf] at hl

end Bridge.Close
