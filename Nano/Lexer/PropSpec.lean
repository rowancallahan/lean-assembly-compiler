/- Nano/Lexer/PropSpec: the SPECIFICATION of the propositional spellings of an `if` condition: `=` `≠` `≤` `≥` `∧` `∨` `¬` (the first part of the
desugaring stage `C.t10`, code `C.t138`; used by `DsSpec.ds`), independent of its code.  Lean (Init/Prelude.lean, Init/Notation.lean, 4.35.0-rc3):

    infix:50 " = "   infix:50 " ≠ "   infix:50 " ≤ "   infix:50 " ≥ "     infixr:35 " ∧ "   infixr:30 " ∨ "   notation:max "¬" p:40
    infix:50 " == "  infix:50 " != "  infix:50 " <= "  infix:50 " >= "    infixl:35 " && "  infixl:30 " || "  notation:max "!" b:40

Same strengths, line by line, so each token becomes the one below it (`old`), and an `if` takes the same branch (`eq_if` .. `not_if`).  From here on
the two spellings are one: what nano refuses or accepts for `==`, it does for `=`.  Two texts must be refused HERE, because they are the same as an
accepted one afterwards:
* A MIXTURE.  `&&` groups to the left and `∧` to the right, so `a && b ∧ c` and `a || b ∨ c` do not parse in Lean.  A condition that has `&&` or `||`
  as well as `∧` or `∨` is refused (`fam`), also where Lean accepts it (`a ∧ b && c`, `(a && b) ∧ c`): narrower than Lean on purpose.
* `=~` is one token in Lean (`a=~~~b` is an error; `a = ~~~b` is not).  The lexer gives it its own token, 84, the last
  one, which is refused.
A condition is delimited without a stack: the memory `m` starts anew at every `def` and at every `if` that stands in no parenthesis.  An `if` inside a
condition always stands in one, so the memory is never lost too early; the conditions of all `if`s inside parentheses count as one. -/
import Nano.Lexer.TokSplit
namespace PropSpec
open DsSpec (splitTok)

theorem eq_if {α : Type} (a b : UInt64) (x y : α) : (if a = b then x else y) = if a == b then x else y := by simp
theorem ne_if {α : Type} (a b : UInt64) (x y : α) : (if a ≠ b then x else y) = if a != b then x else y := by simp
theorem and_if {α : Type} (p q : Bool) (x y : α) : (if p ∧ q then x else y) = if p && q then x else y := by simp
theorem or_if {α : Type} (p q : Bool) (x y : α) : (if p ∨ q then x else y) = if p || q then x else y := by simp
theorem not_if {α : Type} (p : Bool) (x y : α) : (if ¬ p then x else y) = if !p then x else y := by simp

/-- the token that takes the place of `k`: `=` 83 is `==` 23; `≥` 77, `≤` 78, `≠` 79, `∧` 80, `∨` 81, `¬` 82 are 16 above `>=` `<=` `!=` `&&` `||` `!` -/
def old (k : UInt64) : UInt64 := if k = 83 then 23 else if 77 ≤ k ∧ k ≤ 82 then k - 16 else k
/-- 1: `&&` `||`; 2: `∧` `∨`; 0: another token -/
def fam (k : UInt64) : Nat := if k = 64 ∨ k = 65 then 1 else if k = 80 ∨ k = 81 then 2 else 0

/-- one token `a` at paren depth `d`, where `m` is the family seen in this condition (0: none): the words written, the new `d` and `m` -/
def one (a : List UInt64) (d m : Nat) : Option (List UInt64 × Nat × Nat) := match a with
  | [k] =>
    if k = 6 then some ([6], d + 1, m)
    else if k = 7 then some ([7], d - 1, m)
    else if k = 1 then some ([1], 0, 0)
    else if k = 32 then some ([32], d, if d = 0 then 0 else m)
    else if k = 84 ∨ k = 85 ∨ fam k + m = 3 then none
    else if d = 0 ∧ (k = 9 ∨ k = 13 ∨ k = 18 ∨ k = 19 ∨ k = 33 ∨ k = 34) then some ([k], 0, 0)
    else some ([k], d, if fam k = 0 then m else fam k)
  | _ => some (a, d, m)

def go : Nat → List UInt64 → Nat → Nat → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => some []
  | f + 1, ts, d, m => (splitTok ts).bind fun (a, r) => (one a d m).bind fun (w, d', m') => (go f r d' m').map (w ++ ·)

/-- **the propositional spellings become the old ones** -/
def props (ts : List UInt64) : Option (List UInt64) := go (ts.length + 1) ts 0 0

end PropSpec
