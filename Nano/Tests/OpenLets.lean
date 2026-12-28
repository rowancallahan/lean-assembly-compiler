/- Nano/Tests/OpenLets: the rule for lets whose value is still open (`NumSpec.openP`) after its change of 2026-12-28 (Testing/notes/OPTION_DESIGN.md) refuses everything it refused before. -/
import Nano.Parser.NumSpec
open ParSpec NumSpec
/-! ## the rule for open lets before 2026-12-28: it looked at calls of def 0 only, and only if def 0 was an identity function -/
def openN0 (f : Nat) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(i == 0 && waits f e)
  | _ => true
def openP0 (f : Nat) (p : List DefA) : Bool := match p with
  | [] => true
  | d :: _ => !isId d.body || p.all fun d => (nodes f d.body).all (openN0 f)
/-- **the new rule accepts nothing that the old one refused** -/
theorem openP_old {f : Nat} {p : List DefA} (h : openP f p = true) : openP0 f p = true := by
  cases p with
  | nil => rfl
  | cons d q =>
    by_cases hd : isId d.body = true
    · simp only [openP0, openP, List.all_eq_true, Bool.or_eq_true] at h ⊢
      refine .inr fun a ha n hn => ?_
      have := h a ha n hn
      cases n with
      | letE s w v b =>
        cases v with
        | call i as =>
          match as with
          | [] => rfl
          | _ :: _ :: _ => rfl
          | [e] => cases i with
            | zero => simpa [openN, openN0, isAt, hd] using this
            | succ i => simp [openN0]
        | _ => rfl
      | _ => rfl
    · simp [openP0, hd]
