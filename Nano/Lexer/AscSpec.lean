/- Nano/Lexer/AscSpec: TYPE ASCRIPTION ON A LET (Testing/notes/STRICT_GAPS.md, section 4).  TRUSTED: `dsA` is part of
`DsSpec.ds`.  `let x : UInt64 := E; B` means `let x := @ (E); B`, where `@` (not a Lean name, no text can write it) is
the def `def @ (a : UInt64) : UInt64 := a`, put before the first declaration of a text that has such a let.  In Lean both forms
elaborate `E` against the expected type `UInt64` and give `x` the type `UInt64`; the value is the same (`@` is the
identity).  `let x : Nat := E; B` is the same with `def & (a : Nat) : Nat := a`; a text with both kinds gets `@` and then
`&`.  The tokens `: UInt64` go, `@ (` is put after the `:=` and `)` before the `;` that ends this let (lets and
their `;` nest like brackets; by this stage every let has its `;`).  Any other ascription (`: List UInt8`, a
tuple) is left as it is, and the parser rejects it.  A text with neither is unchanged. -/
import Nano.Lexer.DotSpec
namespace AscSpec
open DsSpec

/-- the identifier `@` -/
def IDN : List UInt64 := [14, 1, 64, 0]

/-- `def @ ( a : UInt64 ) : UInt64 := a` -/
def IDDEF : List UInt64 := [1, 14, 1, 64, 0, 6, 14, 1, 97, 0, 8, 3, 7, 8, 3, 9, 14, 1, 97, 0]

/-- the identifier `&` -/
def IDK : List UInt64 := [14, 1, 38, 0]

/-- `def & ( a : Nat ) : Nat := a` -/
def IDDEFK : List UInt64 := [1, 14, 1, 38, 0, 6, 14, 1, 97, 0, 8, 35, 7, 8, 35, 9, 14, 1, 97, 0]

/-- a let's name and `: UInt64 :=` or `: Nat :=` (`r`: the tokens after `let`): the name, the identity of the type and the
tokens after the `:=` -/
def ascHead (r : List UInt64) : Option (List UInt64 × List UInt64 × List UInt64) :=
  match splitTok r with
  | some (n, r1) =>
    if n.head? = some 14 ∧ r1.take 3 = [8, 3, 9] then some (n, IDN, r1.drop 3)
    else if n.head? = some 14 ∧ r1.take 3 = [8, 35, 9] then some (n, IDK, r1.drop 3) else none
  | none => none

/-- the rewrite: `st` holds one flag per let whose `;` is still to come (innermost first), `true` for an ascribed
let -/
def asc : Nat → List UInt64 → List Bool → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, st => (splitTok ts).bind fun (a, r) =>
    if a = [2] then
      match ascHead r with
      | some (n, i, r2) => (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: i ++ 6 :: o
      | none => (asc f r (false :: st)).map (2 :: ·)
    else if a = [13] then
      (asc f r st.tail).map fun o => (if st.head? = some true then [7] else []) ++ 13 :: o
    else (asc f r st).map (a ++ ·)

/-- no `let`, name, `: k :=` (`k`: the token of the type) -/
def noAsc (k : UInt64) : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) =>
      !(a == [2] && (match splitTok r with | some (n, r') => n.head? == some 14 && r'.take 3 == [8, k, 9] | none => false)) &&
        noAsc k f r

/-- **the ascription stage**: a text without an ascribed let is unchanged; else the rewrite after the def of `@`, of `&`, or of both
(the declaration of `Option`, `DotSpec.OPT`, stays in front of it: `TypSpec.tyDs`); fewer than 2^24 words out -/
def dsA (ts : List UInt64) : Option (List UInt64) :=
  let a := noAsc 3 (ts.length + 1) ts
  let b := noAsc 35 (ts.length + 1) ts
  if a && b then some ts
  else
    let p := if DotSpec.OPT.isPrefixOf ts then DotSpec.OPT else []
    let q := p ++ (if a then [] else IDDEF) ++ (if b then [] else IDDEFK)
    (asc (ts.length + 1) (ts.drop p.length) []).bind fun o => if (q ++ o).length < 2 ^ 24 then some (q ++ o) else none

end AscSpec
