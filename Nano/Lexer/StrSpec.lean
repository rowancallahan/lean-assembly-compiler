/- Nano/Lexer/StrSpec: CONSTANT TEXTS (Testing/notes/TEXTS.md), the first step of the desugaring.  TRUSTED: `strs` is part of `DsSpec.ds`.
In Lean `puts o "text"` appends the bytes of the text to `o` (`puts` is in the prelude).  nano has no type `String`; a program can only name its own texts, so
the type is the enum of them: the k-th text of the program is the constructor k of a hidden `inductive`, the word `String` is that type, and `puts` is a hidden def
that matches on it.  All hidden names start with the byte `"`, which no name in a program can.  The declarations written in front of the program (after its opening
`namespace` and `section` lines) are, for the texts t1 t2 ..,

    def "b : Nat → UInt64 → Bytes → List UInt8 | 0, s, o => o | n + 1, s, o => if s == 0 then o else "b n (s >>> 8) (put o s)
    def "w (o : Bytes) (a b c d : UInt64) : List UInt8 := let o := "b 8 a o; let o := "b 8 b o; ..; o
    inductive "T where | "1 | "2 ..
    def "i (s : "T) : "T := s
    def "p (o : Bytes) (s : "T) : List UInt8 := match s with | ."1 => ("w ("w o 1 2 3 4) 5 6 7 8) | ..

where the numbers of a text are its bytes, eight in each, the first byte lowest, filled with 0 (no text has the byte 0): `words_bytes`.  The types stage then refuses a
text where no `String` may stand, and more texts than an enum has constructors.  A text in the program becomes `("i "T."k)`, `"i` the identity on `"T`: a call is
no pattern, so `| "a" =>` is refused (Lean reads it as a test, which would need a last arm).  `==` on two texts is refused, for `"T` derives nothing. -/
import Nano.Lexer.TokSplit
namespace StrSpec
open DsSpec (splitTok first)

/-- the text of the token `88 (1 b)* 0` -/
def textTok : List UInt64 → Option (List UInt64 × List UInt64)
  | 0 :: r => some ([], r)
  | 1 :: b :: r => (textTok r).map fun (w, r') => (b :: w, r')
  | _ => none
/-- the defs of `"b` and `"w`, then `inductive "T where` -/
def PRE : List UInt64 :=
  [1, 14, 1, 34, 1, 98, 0, 8, 35, 17, 3, 17, 4, 17, 37, 38, 18, 5, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 1, 115, 0, 15, 14, 1, 111, 0, 19, 14, 1, 111, 0, 18, 14, 1, 110, 0, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0, 15,
   14, 1, 115, 0, 15, 14, 1, 111, 0, 19, 32, 14, 1, 115, 0, 23, 5, 0, 0, 0, 0, 0, 0, 0, 0, 33, 14, 1, 111, 0, 34, 14, 1, 34, 1, 98, 0, 14, 1, 110, 0, 6, 14, 1, 115, 0, 29, 5, 8, 0, 0, 0, 0, 0, 0, 0, 7,
   6, 42, 14, 1, 111, 0, 14, 1, 115, 0, 7, 1, 14, 1, 34, 1, 119, 0, 6, 14, 1, 111, 0, 8, 4, 7, 6, 14, 1, 97, 0, 14, 1, 98, 0, 14, 1, 99, 0, 14, 1, 100, 0, 8, 3, 7, 8, 37, 38, 9, 2, 14, 1, 111, 0, 9, 14,
   1, 34, 1, 98, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 14, 1, 97, 0, 14, 1, 111, 0, 13, 2, 14, 1, 111, 0, 9, 14, 1, 34, 1, 98, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 14, 1, 98, 0, 14, 1, 111, 0, 13, 2, 14, 1, 111, 0, 9,
   14, 1, 34, 1, 98, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 14, 1, 99, 0, 14, 1, 111, 0, 13, 2, 14, 1, 111, 0, 9, 14, 1, 34, 1, 98, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 14, 1, 100, 0, 14, 1, 111, 0, 13, 14, 1, 111, 0,
   107, 14, 1, 34, 1, 84, 0, 106]
/-- `def "i (s : "T) : "T := s`, then `def "p (o : Bytes) (s : "T) : List UInt8 := match s with` -/
def MID : List UInt64 :=
  [1, 14, 1, 34, 1, 105, 0, 6, 14, 1, 115, 0, 8, 14, 1, 34, 1, 84, 0, 7, 8, 14, 1, 34, 1, 84, 0, 9, 14, 1, 115, 0, 1, 14, 1, 34, 1, 112, 0, 6, 14, 1, 111, 0, 8, 4, 7, 6, 14, 1, 115, 0, 8, 14, 1, 34, 1,
   84, 0, 7, 8, 37, 38, 9, 14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0, 14, 1, 115, 0, 14, 1, 119, 1, 105, 1, 116, 1, 104, 0]
/-- the name `"T` -/
def TY : List UInt64 :=
  [14, 1, 34, 1, 84, 0]
/-- the name `"p` -/
def PN : List UInt64 :=
  [14, 1, 34, 1, 112, 0]
/-- `( "i "T .` -/
def ARG : List UInt64 :=
  [6, 14, 1, 34, 1, 105, 0, 14, 1, 34, 1, 84, 0, 55]
/-- `( "w` -/
def LW : List UInt64 :=
  [6, 14, 1, 34, 1, 119, 0]
/-- the name `o` -/
def ON : List UInt64 :=
  [14, 1, 111, 0]
/-- the name of the constructor of text `k` (from 1): `"` and the byte `128 + k` (no `.`, `@`, `$`, `%`, which the types stage reads in a name) -/
def ctr (k : UInt64) : List UInt64 := [14, 1, 34, 1, 128 + k, 0]

/-- the texts of the program, in order -/
def texts : Nat → List UInt64 → Option (List (List UInt64))
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, 88 :: r => (textTok r).bind fun (w, r') => (texts f r').map (w :: ·)
  | f + 1, ts => (splitTok ts).bind fun (_, r) => texts f r

/-- `| "k` for each of `n` texts, from `k` on -/
def ctrs : Nat → UInt64 → List UInt64
  | 0, _ => []
  | n + 1, k => 18 :: ctr k ++ ctrs n (k + 1)

/-- a text as numbers: 8 bytes each, filled with 0, in blocks of 32 bytes: `( "w` for each block, then `o`, then `a b c d )` for each block.
One call in another, not one `let` after another: a `let` takes a place of the def, and a def has 250 -/
def num (w : List UInt64) : List UInt64 := 5 :: (w ++ List.replicate 8 0).take 8
def opens : Nat → List UInt64 → List UInt64
  | 0, _ => []
  | f + 1, w => if w = [] then [] else LW ++ opens f (w.drop 32)
def blocks : Nat → List UInt64 → List UInt64
  | 0, _ => []
  | f + 1, w => if w = [] then [] else num w ++ num (w.drop 8) ++ num (w.drop 16) ++ num (w.drop 24) ++ 7 :: blocks f (w.drop 32)
/-- the arms `| ."k => ( "w .. o a b c d ) ..` -/
def arms : List (List UInt64) → UInt64 → List UInt64
  | [], _ => []
  | w :: l, k => 18 :: 108 :: ctr k ++ 19 :: opens w.length w ++ ON ++ blocks w.length w ++ arms l (k + 1)

/-- the program itself: the k-th text (from `k`), `String` 89 and `puts` 122 -/
def body : Nat → List UInt64 → UInt64 → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, 88 :: r, k => (textTok r).bind fun (_, r') => (body f r' (k + 1)).map (ARG ++ ctr k ++ 7 :: ·)
  | f + 1, ts, k => (splitTok ts).bind fun (a, r) => (body f r k).map ((if a = [89] then TY else if a = [122] then PN else a) ++ ·)

/-- the scope lines `namespace N`, `section` that open the program, and the rest -/
def scopes : Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _ => none
  | f + 1, ts => match ts with
    | 50 :: r => (scopes f r).map fun (a, b) => (50 :: a, b)
    | 48 :: r => (splitTok r).bind fun (n, r') => (scopes f r').map fun (a, b) => (48 :: n ++ a, b)
    | _ => some ([], ts)

/-- what follows the opening scope lines starts with a declaration (or a closing scope line).  Later stages write `inductive Bool ..` or the hidden defs there: names in this place would become constructors of
that type, or continue a hidden def -/
def start (ts : List UInt64) : Bool := match scopes (ts.length + 1) ts with
  | some (_, r) => first r
  | none => false

/-- one of the words 88, 89, 122 occurs as a token -/
def has : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a == [88] || a == [89] || a == [122] || has f r
    | none => false

/-- **the stage**: a program without a text, `String` and `puts` is unchanged. What follows its scope lines starts with a declaration (`start`, checked by `DsSpec.ds` before), so nothing of it continues the hidden def before it; fewer than 2^24 words out -/
def strs (ts : List UInt64) : Option (List UInt64) :=
  let f := ts.length + 1
  if has f ts = false then some ts else
  (scopes f ts).bind fun (s, r) => (texts f r).bind fun l => (body f r 1).bind fun b =>
    let o := s ++ PRE ++ ctrs l.length 1 ++ MID ++ arms l 1 ++ b
    if l ≠ [] ∧ l.length < 127 ∧ o.length < 2 ^ 24 then some o else none

end StrSpec
