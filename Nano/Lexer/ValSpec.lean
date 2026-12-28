/- Nano/Lexer/ValSpec: A COMPARISON AS A VALUE (`Bool`; Testing/notes/BOOL_DESIGN.md).  TRUSTED: `vals` is part of `DsSpec.ds`, between the pipelines and the conditions.

  `a < b && p`   where a value must come     becomes   `if a < b && p then true else false`
  `C || f k x`, `C && f k x`                 becomes   `if C then true else f k x`, `if C then f k x else false`: a loop may call itself there

In Lean both have the same value.  A value starts after `:=` `=>` `then` `else` `;` `,` `⟨`, and after a `(` that is not the parenthesis of a condition.  WHERE IT ENDS is found by
`look`: before the first `)` `,` `;` `else` `then` `|` `⟩` `}` `with` `=>` or declaration outside parentheses.  Up to there it must have the tokens of a condition only (operands, `isOpnd`,
comparisons, `&&` `||` `!`); if a comparison is mixed with anything else the text is refused.
PROPOSITIONS.  `<` `≤` `>` `≥` `=` `≠` `∧` `∨` `¬` give a `Prop` in Lean, which becomes a `Bool` only where a `Bool` is expected.  If the outermost operator is one of them, the word 115
stands before the `if`, and `TypSpec.opnd` accepts it only where the expected type is `Bool`.
The propositional spellings (77 to 83) are different tokens up to this stage, and `old` ones after it: `PropSpec.props` has refused the mixtures. -/
import Nano.Lexer.DotSpec
import Nano.Lexer.PropSpec
namespace ValSpec
open DsSpec

/-- how weakly a token binds: 1 a comparison, 2 `!` `¬`, 3 `&&` `∧`, 4 `||` `∨`; 0: no operator of a condition -/
def lvl (k : UInt64) : Nat :=
  let k := PropSpec.old k
  if k = 65 then 4 else if k = 64 then 3 else if k = 66 then 2 else if isCmp k then 1 else 0
/-- the operators that give a `Bool`: `==` `!=` `&&` `||` `!` -/
def isBool (k : UInt64) : Bool := k == 23 || (63 ≤ k && k ≤ 66)
/-- the token ends every value -/
def stops (a : List UInt64) : Bool := a == WITH || [1, 7, 13, 15, 18, 19, 33, 34, 101, 103, 105, 107].contains (a.headD 0)
/-- the text or a value ends here -/
def atEnd (ts : List UInt64) : Bool := match splitTok ts with | some (a, _) => stops a | none => true
/-- a call or a name starts here -/
def isCall : List UInt64 → Bool
  | k :: _ => k == 14 || (39 ≤ k && k ≤ 47)
  | [] => false

/-- how the value is written: 0 as it is (no comparison), 1 refused, 2 `if C then true else false`, 3 `if C then true else f`, 4 `if C then f else false`; and: its outermost operator gives a `Bool` -/
def kind (top : Nat) (b tl : Bool) : Nat × Bool := (if top = 0 then 0 else if tl then (if top = 4 then 3 else 4) else 2, b)
/-- the value that starts here, seen up to parenthesis depth `d`: `top` the weakest operator so far, `b`: it gives a `Bool`; `tl`: the last operator was one of these, `&&` or `||`, with a call after it -/
def look : Nat → List UInt64 → Nat → Nat → Bool → Bool → Nat × Bool
  | 0, _, _, _, _, _ => (1, false)
  | f + 1, ts, d, top, b, tl => match splitTok ts with
    | none => if ts = [] ∧ d = 0 then kind top b tl else (1, false)
    | some (a, r) =>
      if a = [6] then look f r (d + 1) top b tl
      else if d ≠ 0 then look f r (if a = [7] then d - 1 else d) top b tl
      else if stops a then kind top b tl
      else
        let k := a.headD 0
        if lvl k ≠ 0 then
          if lvl k = top ∧ 3 ≤ top ∧ isBool k ≠ b then (1, false)
          else look f r d (max top (lvl k)) (if top < lvl k then isBool k else b) (decide (3 ≤ lvl k ∧ top ≤ lvl k) && isCall r)
        else if isOpnd a = true ∧ a ≠ MATCH then look f r d top b tl else (if top = 0 then 0 else 1, false)

/-- `c` is an open value (`go`) -/
def isV (c : Nat) : Bool := decide (2 ≤ c ∧ c ≤ 6)
def T : List UInt64 := DotSpec.bool 111
def F : List UInt64 := DotSpec.bool 112

/-- the rewrite.  `cs`: what is open, innermost first: 0 the text; 1 a condition; 2, 3, 4 a value (`kind`), 5 the call at the end of a value 3, 6 of a value 4; 7 a parenthesis; 8 a parenthesis in a condition.
`st`: 1 a value starts here, 2 an operand of `&&` `||` `!` or a whole condition starts here, 0 neither -/
def go : Nat → List UInt64 → List Nat → Nat → Option (List UInt64)
  | 0, _, _, _ => none
  | f + 1, ts, cs, st =>
    let k := look (ts.length + 1) ts 0 0 false false
    if st = 1 ∧ k.1 ≠ 0 then
      if k.1 = 1 then none else (go f ts (k.1 :: cs) 2).map ((if k.2 then [32] else [115, 32]) ++ ·)
    else
    let c := cs.headD 0
    if isV c = true ∧ atEnd ts = true then
      (go f ts cs.tail 0).map ((if c = 2 then [33] ++ T ++ [34] ++ F else if c = 6 then [34] ++ F else []) ++ ·)
    else if ts = [] then (if cs = [0] then some [] else none)
    else (splitTok ts).bind fun (a, r) =>
      let k := a.headD 0
      if k = 6 then (go f r ((if st = 2 then 8 else 7) :: cs) (if st = 2 then 2 else 1)).map ([6] ++ ·)
      else if k = 7 then (if c = 7 ∨ c = 8 then (go f r cs.tail 0).map ([7] ++ ·) else none)
      else if k = 32 then (go f r (1 :: cs) 2).map ([32] ++ ·)
      else if k = 33 then (if c = 1 then (go f r cs.tail 1).map ([33] ++ ·) else none)
      else if (c = 3 ∧ PropSpec.old k = 65 ∨ c = 4 ∧ PropSpec.old k = 64) ∧ (look (r.length + 1) r 0 0 false false).1 = 0 then
        (go f r ((c + 2) :: cs.tail) 0).map ((if c = 3 then [33] ++ T ++ [34] else [33]) ++ ·)
      else
        (go f r cs (if k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102 then 1 else if 2 ≤ lvl k then 2 else 0)).map
          ((if 77 ≤ k ∧ k ≤ 83 then [PropSpec.old k] else a) ++ ·)

/-- **the stage**.  A text without a propositional spelling and without such a value is unchanged; one with such a value has the enum `Bool` before it (`DotSpec.BOOL`); fewer than 2^24 words -/
def vals (ts : List UInt64) : Option (List UInt64) :=
  (go (3 * ts.length + 3) ts [0] 0).bind fun o =>
    let o' := if ts.length < o.length ∧ ¬ (ts.getD 0 0 = 107 ∧ ts.getD 3 0 = 35) then DotSpec.BOOL ++ o else o
    if o'.length < 2 ^ 24 then some o' else none

/-- after the `then` of an `if`: no comparison may follow in the parenthesis that holds the `if` -/
def ban : List Nat → List Nat
  | 8 :: l => 7 :: l
  | l => l

/-- a sufficient test, linear, that the stage changes nothing: comparisons occur only in the conditions of `if` (`noVal_go`).  `S` as `cs` in `go` -/
def noVal : Nat → List UInt64 → List Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, ts, S, st => match splitTok ts with
    | none => ts.isEmpty && S == [0]
    | some (a, r) =>
      let k := a.headD 0
      let c := S.headD 0
      if k = 6 then noVal f r ((if st = 2 then 8 else 7) :: S) (if st = 2 then 2 else 1)
      else if k = 7 then (c == 7 || c == 8) && noVal f r S.tail 0
      else if k = 32 then noVal f r (1 :: S) 2
      else if k = 33 then c == 1 && (ban S.tail).headD 0 != 1 && noVal f r (ban S.tail) 1
      else if lvl k ≠ 0 then decide (k < 77) && (c == 1 || c == 8) && noVal f r S (if 2 ≤ lvl k then 2 else 0)
      else if k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102 then c != 1 && c != 8 && noVal f r S 1
      else decide (k < 77 ∨ 83 < k) && noVal f r S 0

end ValSpec
