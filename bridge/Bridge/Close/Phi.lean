/- Bridge.Close.Phi (CLOSE-B): a term with closed levels and `.never` binder data denotes the same set at every
level assignment (given `CvalParams`). This lets a new constant's value be chosen once, independently of `φ`, so
`CvalParams` survives the extension (`Model.extend_params`). -/
import Bridge.Close.Mono
import Bridge.Real.Levels

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- a level with no parameter -/
def lcl : Level → Bool
  | .zero => true
  | .succ u => lcl u
  | .max u v | .imax u v => lcl u && lcl v
  | .param _ => false

theorem eval_lcl {φ φ' : LevelParam → Nat} : ∀ {u : Level}, lcl u = true → Level.eval φ u = Level.eval φ' u
  | .zero, _ => rfl
  | .succ u, h => by
    simp only [lcl] at h; simp only [Level.eval, eval_lcl (φ := φ) (φ' := φ') h]
  | .max u v, h => by
    simp only [lcl, Bool.and_eq_true] at h
    simp only [Level.eval, eval_lcl (φ := φ) (φ' := φ') h.1, eval_lcl (φ := φ) (φ' := φ') h.2]
  | .imax u v, h => by
    simp only [lcl, Bool.and_eq_true] at h
    simp only [Level.eval, eval_lcl (φ := φ) (φ' := φ') h.1, eval_lcl (φ := φ) (φ' := φ') h.2]
  | .param _, h => by simp [lcl] at h

/-- closed levels everywhere, `.never` binder data, no projection, let or string literal -/
def ecl : Expr → Bool
  | .bvar _ => true
  | .sort u => lcl u
  | .const _ us => us.all lcl
  | .app f a => ecl f && ecl a
  | .lam t b m | .forallE t b m => ecl t && ecl b && m.pw == .never
  | .lit (.natVal _) => true
  | _ => false

theorem regime_ecl {φ φ' : LevelParam → Nat} {m : BinderMeta} (h : (m.pw == .never) = true) :
    regime φ m.pw = regime φ' m.pw := by
  have : m.pw = .never := by simpa using h
  rw [this, EngineLam.regime_never, EngineLam.regime_never]

/-- **φ-independence** -/
theorem den_phi {M : Model V env} (hP : CvalParams M) {φ φ' : LevelParam → Nat} {ρ : BVarIdx → V} {e : Expr} {v : V}
    (h : Denotes M.cval env φ ρ e v) (he : ecl e = true) : Denotes M.cval env φ' ρ e v := by
  induction h with
  | bvar => exact .bvar
  | @sort ρ u =>
    have e1 : Level.eval φ u = Level.eval φ' u := eval_lcl (by simpa [ecl] using he)
    rw [e1]; exact .sort
  | @const ρ n us ci hf hlen =>
    have hu : ∀ u ∈ us, lcl u = true := by simpa [ecl] using he
    exact const_move hP (.const (ρ := ρ) hf hlen) (List.map_congr_left fun u hu' => eval_lcl (hu u hu'))
  | app _ _ ihf iha =>
    simp only [ecl, Bool.and_eq_true] at he; exact .app (ihf he.1) (iha he.2)
  | @lam ρ ty body m A F _ _ hP0 ihA ihF =>
    simp only [ecl, Bool.and_eq_true] at he
    rw [regime_ecl (φ' := φ') he.2]
    exact .lam (ihA he.1.1) (fun x hx => ihF x hx he.1.2) (by rw [← regime_ecl (φ := φ) he.2]; exact hP0)
  | @pi ρ ty body m A B _ _ hP0 ihA ihB =>
    simp only [ecl, Bool.and_eq_true] at he
    rw [regime_ecl (φ' := φ') he.2]
    exact .pi (ihA he.1.1) (fun x hx => ihB x hx he.1.2) (by rw [← regime_ecl (φ := φ) he.2]; exact hP0)
  | proj_table => simp [ecl] at he
  | proj_fst => simp [ecl] at he
  | proj_snd => simp [ecl] at he
  | @natLit ρ k X _ ih => exact .natLit (ih (by cases k <;> rfl))
  | strLit => simp [ecl] at he

end Bridge.Close
