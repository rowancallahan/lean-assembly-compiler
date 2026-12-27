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

end DsSpec
