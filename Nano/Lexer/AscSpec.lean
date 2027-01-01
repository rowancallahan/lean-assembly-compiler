/- Nano/Lexer/AscSpec: TYPE ASCRIPTION ON A LET AND ON A NUMBER (Testing/notes/STRICT_GAPS.md, section 4).  TRUSTED: `dsA` is part of
`DsSpec.ds`.  `let x : UInt64 := E; B` means `let x := @ (E); B`, where `@` (not a Lean name, no text can write it) is
the def `def @ (a : UInt64) : UInt64 := a`, put before the first declaration of a text that has such a let.  In Lean both forms
elaborate `E` against the expected type `UInt64` and give `x` the type `UInt64`; the value is the same (`@` is the
identity).  `let x : Nat := E; B` is the same with `def & (a : Nat) : Nat := a`; a text with both kinds gets `@` and then
`&`.  The tokens `: UInt64` go, `@ (` is put after the `:=` and `)` before the `;` that ends this let (lets and
their `;` nest like brackets; by this stage every let has its `;`).  A number with
its type, `(8 : UInt64)` or `(3 : Nat)`, means `(@ 8)` or `(& 3)`: again both elaborate the number against the type.  Any other
ascription (`: List UInt8`, a tuple, `(a + 1 : UInt64)`) is left as it is, and the parser rejects it.  A text with none is unchanged. -/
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

/-- the identifier `@8` -/
def IDB : List UInt64 := [14, 1, 64, 1, 56, 0]
/-- `def @8 ( a : UInt8 ) : UInt8 := a` -/
def IDDEFB : List UInt64 := [1, 14, 1, 64, 1, 56, 0, 6, 14, 1, 97, 0, 8, 38, 7, 8, 38, 9, 14, 1, 97, 0]

/-- the identifier `@32` -/
def IDW : List UInt64 := [14, 1, 64, 1, 51, 1, 50, 0]
/-- `def @32 ( a : UInt32 ) : UInt32 := a` -/
def IDDEFW : List UInt64 := [1, 14, 1, 64, 1, 51, 1, 50, 0, 6, 14, 1, 97, 0, 8, 96, 7, 8, 96, 9, 14, 1, 97, 0]

/-- `@a`, `@w`, `@y`, `@z`: the identities of `Array UInt64`, `Array UInt32`, `Array UInt8`, `ByteArray` -/
def arrI : List (List UInt64 × List UInt64) := [([97, 3], [14, 1, 64, 1, 97, 0]), ([97, 96], [14, 1, 64, 1, 119, 0]), ([97, 38], [14, 1, 64, 1, 121, 0]), ([98], [14, 1, 64, 1, 122, 0])]
def arrDef (t i : List UInt64) : List UInt64 := [1] ++ i ++ [6, 14, 1, 97, 0, 8] ++ t ++ [7, 8] ++ t ++ [9, 14, 1, 97, 0]
/-- a token that starts with `x`, then `: UInt64` or `: Nat`, then the token `z`: the first token, the identity of the type and the tokens after `z` -/
def ascHead (x z : UInt64) (r : List UInt64) : Option (List UInt64 × List UInt64 × List UInt64) :=
  match splitTok r with
  | some (n, r1) =>
    if n.head? = some x ∧ r1.take 3 = [8, 3, z] then some (n, IDN, r1.drop 3)
    else if n.head? = some x ∧ r1.take 3 = [8, 38, z] then some (n, IDB, r1.drop 3)
    else if n.head? = some x ∧ r1.take 3 = [8, 96, z] then some (n, IDW, r1.drop 3)
    else if n.head? = some x ∧ r1.take 3 = [8, 35, z] then some (n, IDK, r1.drop 3)
    else if n.head? = some x then (arrI.find? fun (t, _) => ([8] ++ t ++ [z]).isPrefixOf r1).map fun (t, i) => (n, i, r1.drop (t.length + 2)) else none
  | none => none

/-- an ascription after the token `a`: `let` name `: UInt64 :=`, or `(` number `: UInt64 )`; the same with `Nat` -/
def asc1 (a r : List UInt64) : Option (List UInt64 × List UInt64 × List UInt64) :=
  if a = [2] then ascHead 14 9 r else if a = [6] then ascHead 5 7 r else none

/-- the rewrite: `st` holds one flag per let whose `;` is still to come (innermost first), `true` for an ascribed
let -/
def asc : Nat → List UInt64 → List Bool → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, st => (splitTok ts).bind fun (a, r) =>
    match asc1 a r with
    | some (n, i, r2) =>
      if a = [2] then (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: i ++ 6 :: o
      else (asc f r2 st).map fun o => 6 :: i ++ n ++ 7 :: o
    | none =>
      if a = [2] then (asc f r (false :: st)).map (2 :: ·)
      else if a = [13] then (asc f r st.tail).map fun o => (if st.head? = some true then [7] else []) ++ 13 :: o
      else (asc f r st).map (a ++ ·)

/-- no ascription with the identity `i` -/
def noAsc (i : List UInt64) : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => !((asc1 a r).any fun h => h.2.1 == i) && noAsc i f r

/-- **the ascription stage**: a text without an ascription is unchanged; else the rewrite after the def of `@`, of `&`, or of both
(the declaration of `Option`, `DotSpec.OPT`, stays in front of it: `TypSpec.tyDs`); fewer than 2^24 words out -/
def dsA (ts : List UInt64) : Option (List UInt64) :=
  let a := noAsc IDN (ts.length + 1) ts
  let c := noAsc IDB (ts.length + 1) ts
  let w := noAsc IDW (ts.length + 1) ts
  let b := noAsc IDK (ts.length + 1) ts
  let ar := arrI.filter fun (_, i) => !noAsc i (ts.length + 1) ts
  if a && b && c && w && ar.isEmpty then some ts
  else
    let p := if DotSpec.OPT.isPrefixOf ts then DotSpec.OPT else []
    let q := p ++ (if a then [] else IDDEF) ++ (if b then [] else IDDEFK) ++ (if c then [] else IDDEFB) ++ (if w then [] else IDDEFW) ++ ar.flatMap fun (t, i) => arrDef t i
    (asc (ts.length + 1) (ts.drop p.length) []).bind fun o => if (q ++ o).length < 2 ^ 24 then some (q ++ o) else none

end AscSpec
