/- Nano/Tests/OpenLets: the rule for lets whose value is still open (`NumSpec.openP`) after its change of 2026-12-29 (Testing/notes/OPTION_DESIGN.md).  It knows nano's own identity
functions by their kind, no longer by their body; so a user's own identity function is an ordinary call, and nothing else changes. -/
import Nano.Parser.NumSpec
open ParSpec NumSpec
/-- the body `a` of `def @ (a : UInt64) : UInt64 := a` -/
def isId : Nd → Bool | .loc 0 1 => true | _ => false
/-! ## the rule from 2026-12-28 on: every def with the body `a` -/
def isAtB (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => isId d.body
def openNB (f : Nat) (p : List DefA) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(isAtB p i && waits f e)
  | _ => true
def openPB (f : Nat) (p : List DefA) : Bool := p.all fun d => (nodes f d.body).all (openNB f p)
/-- **where only nano's own defs are identity functions on one word, the two rules are equal** -/
theorem openP_body {f : Nat} {p : List DefA} (h : ∀ d ∈ p, isId d.body = (d.kind == 2 && d.nres == 1)) : openP f p = openPB f p := by
  have e : isAt p = isAtB p := by
    funext i; unfold isAt isAtB
    cases hd : p[i]? with
    | none => rfl
    | some d => simp [h d (List.mem_of_getElem? hd)]
  have : openN f p = openNB f p := by funext n; unfold openN openNB; rw [e]; rfl
  simp only [openP, openPB, this]
