/- Nano/Lexer/NameSpec: DEF NAMES against Lean's root names (Testing/notes/STRICT_GAPS.md).  TRUSTED: `keep` is part of
`DsSpec.ds`.  Lean rejects a top-level `def n` when `n` is already a constant of its initial environment
(`def flip`: "'flip' has already been declared"), and a def named like an `export` alias (`max` for `Max.max`) makes
every use of the name ambiguous.  So the name of a def (the identifier token right after a `def` token) may not be
one of `rootNames` (NameData.lean: generated from the pinned toolchain, Lean 4.35.0-rc3, by
Testing/nano/v2self/names/gen_names.sh).  Stricter than Lean: inside a `namespace` the def would be accepted.
Parameters and let names are not checked: a local shadows a constant in Lean as in nano.  Not the lexer's rule for
identifiers (keywords: Lex2Spec). -/
import Nano.Lexer.NameData
namespace NameSpec

/-- the characters of an identifier token, from the words after its `14`: `(1 b)* 0` -/
def nm : List UInt64 → List Nat
  | 1 :: b :: r => b.toNat :: nm r
  | _ => []

/-- the words after an identifier token, from the words after its `14` -/
def skip : List UInt64 → List UInt64
  | 1 :: _ :: r => skip r
  | _ :: r => r
  | [] => []

/-- the name of the identifier token the words start with, if they start with one -/
def dn : List UInt64 → Option (List Nat)
  | 14 :: r => some (nm r)
  | _ => none

/-- token by token (a number `5` + 8 words, an identifier `14 (1 b)* 0`, else one word): the identifier after a
`def` (word `1`) is not a root name -/
def okT : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, t :: r =>
    if t = 5 then okT f (r.drop 8)
    else if t = 14 then okT f (skip r)
    else if t = 1 then (match dn r with | some w => !rootNames.contains w && okT f r | none => okT f r)
    else okT f r

/-- **no def is named like a root name of Lean** -/
def namesOk (ts : List UInt64) : Bool := okT (ts.length + 1) ts

/-- the words, if `namesOk` -/
def keep (ts : List UInt64) : Option (List UInt64) := if namesOk ts then some ts else none

end NameSpec
