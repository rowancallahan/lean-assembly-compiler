/- Nano/Lexer/AscSpec: TYPE ASCRIPTION ON A LET (Testing/notes/STRICT_GAPS.md, section 4).  TRUSTED: `dsA` is part of
`DsSpec.ds`.  `let x : UInt64 := E; B` means `let x := @ (E); B`, where `@` (not a Lean name, no text can write it) is
the def `def @ (a : UInt64) : UInt64 := a`, put before the first declaration of a text that has such a let.  In Lean both forms
elaborate `E` against the expected type `UInt64` and give `x` the type `UInt64`; the value is the same (`@` is the
identity).  The tokens `: UInt64` go, `@ (` is put after the `:=` and `)` before the `;` that ends this let (lets and
their `;` nest like brackets; by this stage every let has its `;`).  Any other ascription (`: Nat`, `: List UInt8`, a
tuple) is left as it is, and the parser rejects it.  A text without `let x : UInt64 :=` is unchanged. -/
import Nano.Lexer.DotSpec
namespace AscSpec
open DsSpec

/-- the identifier `@` -/
def IDN : List UInt64 := [14, 1, 64, 0]

/-- `def @ ( a : UInt64 ) : UInt64 := a` -/
def IDDEF : List UInt64 := [1, 14, 1, 64, 0, 6, 14, 1, 97, 0, 8, 3, 7, 8, 3, 9, 14, 1, 97, 0]

/-- a let's name and `: UInt64 :=` (`r`: the tokens after `let`): the name and the tokens after the `:=` -/
def ascHead (r : List UInt64) : Option (List UInt64 × List UInt64) :=
  match splitTok r with
  | some (n, r1) => if n.head? = some 14 ∧ r1.take 3 = [8, 3, 9] then some (n, r1.drop 3) else none
  | none => none

/-- the rewrite: `st` holds one flag per let whose `;` is still to come (innermost first), `true` for an ascribed
let -/
def asc : Nat → List UInt64 → List Bool → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, st => (splitTok ts).bind fun (a, r) =>
    if a = [2] then
      match ascHead r with
      | some (n, r2) => (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: IDN ++ 6 :: o
      | none => (asc f r (false :: st)).map (2 :: ·)
    else if a = [13] then
      (asc f r st.tail).map fun o => (if st.head? = some true then [7] else []) ++ 13 :: o
    else (asc f r st).map (a ++ ·)

/-- no token `let`, name, `: UInt64 :=` -/
def noAsc : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) =>
      !(a == [2] && (match splitTok r with | some (n, r') => n.head? == some 14 && r'.take 3 == [8, 3, 9] | none => false)) &&
        noAsc f r

/-- **the ascription stage**: a text without an ascribed let is unchanged; else the rewrite after the def of `@`
(the declaration of `Option`, `DotSpec.OPT`, stays in front of it: `TypSpec.tyDs`); fewer than 2^24 words out -/
def dsA (ts : List UInt64) : Option (List UInt64) :=
  if noAsc (ts.length + 1) ts then some ts
  else
    let p := if DotSpec.OPT.isPrefixOf ts then DotSpec.OPT else []
    (asc (ts.length + 1) (ts.drop p.length) []).bind fun o => if (p ++ IDDEF ++ o).length < 2 ^ 24 then some (p ++ IDDEF ++ o) else none

end AscSpec
