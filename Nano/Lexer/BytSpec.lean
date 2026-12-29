/- Nano/Lexer/BytSpec: **`Bytes`** (`abbrev Bytes := List UInt8` in the prelude; Testing/notes/READ_BUILT.md), the last step of the desugaring (`DsSpec.ds`).
`Bytes` means `List UInt8`, and says to nano that the list is one that the program built, not its input.  The parser takes a def's first `List UInt8` for the input;
if that is written `Bytes`, the word `def` (1) becomes 21, and the parser takes it for a built list (`ParSpec.pDef`).  In `m` it is the input all the same.
Lean sees no difference, and neither does the meaning: `rd o i` is the same byte, and what does not fit is refused. -/
import Nano.Lexer.TokSplit
namespace BytSpec
open DsSpec (splitTok)

/-- the words 4 (`Bytes`) in a text -/
def has : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a == [4] || has f r
    | none => false
/-- in the head of a def, up to `:=` or the first `|`: `Bytes` comes before `List` -/
def head : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a == [4] || (a != [37] && a != [9] && a != [18] && head f r)
    | none => false
/-- `Bytes` becomes `List UInt8`; a `def` whose first list is `Bytes`, other than `m`, becomes 21 -/
def byt : Nat → List UInt64 → Option (List UInt64)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, k :: ts => (splitTok (k :: ts)).bind fun (a, r) =>
    (byt f r).map ((if a = [1] then (if head f r ∧ r.take 4 ≠ [14, 1, 109, 0] then [21] else [1]) else if a = [4] then [37, 38] else a) ++ ·)
/-- the step: a text without `Bytes` is unchanged; fewer than 2^24 words out -/
def byts (ts : List UInt64) : Option (List UInt64) :=
  if has (ts.length + 1) ts then (byt (ts.length + 1) ts).bind fun o => if o.length < 2 ^ 24 then some o else none else some ts

end BytSpec
