/- Nano/Lexer/TokSplit: the first token of a token-word list, shared by the specifications of the desugaring stage
(`DsSpec`, Nano/Lexer/DsSpec.lean; `PipeSpec`, Nano/Lexer/PipeSpec.lean).  A token is `5` + 8 value words, `14 (1 b)* 0`
(an identifier) or one word. -/
import Nano.Main.Prelude
namespace DsSpec

/-- the identifiers `match`, `with` -/
def MATCH : List UInt64 := [14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0]
def WITH : List UInt64 := [14, 1, 119, 1, 105, 1, 116, 1, 104, 0]

/-- the rest of an identifier token after its `14`: `(1 b)* 0` -/
def identTok : List UInt64 → Option (List UInt64 × List UInt64)
  | 0 :: r => some ([0], r)
  | 1 :: b :: r => (identTok r).map fun (w, r') => (1 :: b :: w, r')
  | _ => none

/-- the identifier `_` -/
def WILD : List UInt64 := [14, 1, 95, 0]

/-- the first token and the rest -/
def splitTok : List UInt64 → Option (List UInt64 × List UInt64)
  | [] => none
  | k :: r =>
    if k = 5 then (if 8 ≤ r.length then some (5 :: r.take 8, r.drop 8) else none)
    else if k = 14 then (identTok r).map fun (w, r') => (14 :: w, r')
    else some ([k], r)

/-- a text starts with a declaration: `def`, `structure`, `inductive` or a scope line (48 to 51).  The stages may write `inductive Bool ..` in front of it, and names before the first declaration would become constructors of that type -/
def first (ts : List UInt64) : Bool := match ts with
  | k :: _ => k == 1 || k == 105 || k == 107 || (decide (48 ≤ k) && decide (k ≤ 51))
  | [] => false

/-- a comparison token: `<` 20, `==` 23, `>` 60, `>=` 61, `<=` 62, `!=` 63 -/
def isCmp (k : UInt64) : Bool := k == 20 || k == 23 || (60 ≤ k && k ≤ 63)
/-- a token an operand holds at its own depth: a numeral, a name, `+ - * ^^^ / % &&& ||| <<< >>> [ ]`, a prim -/
def isOpnd : List UInt64 → Bool
  | k :: _ => k == 5 || k == 14 || (10 ≤ k && k ≤ 12) || k == 22 || (24 ≤ k && k ≤ 31) || (39 ≤ k && k ≤ 47)
  | [] => false

end DsSpec
