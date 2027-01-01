/- Nano/Lexer/Lex2Spec: the SPECIFICATION of the S lexer (`C.s10`), independent of Lex2's code.
`Lexes x t`: the byte list `x` lexes to the token word list `t`.  One token at a time (`step`), maximal munch:
whitespace (space, newline, a carriage return before a newline: CR LF line ends) is skipped; the operator table is searched longest-first; a word is a maximal run of
[A-Za-z0-9_'] (a keyword/prim, an identifier `14 (1,b)* 0`, or, when it starts with a digit, a decimal number
`5` + 8 little-endian bytes of the value, all characters of the word must then be digits and the value below 2^64, or
it is a numeral with `_` separators or a base prefix `0x` / `0X`, `0b` / `0B`, `0o` / `0O` (`numLit`, Lean's `takeDigitsFn`: same token, value
`numV` below 2^64)).
Trivia (no tokens; Testing/notes/archive/SYNTAX_EXP.md): two dashes up to the newline; a nested block comment
(slash-dash ... dash-slash; unterminated: rejected); a doc comment (slash-dash-dash or slash-dash-bang): as Lean, the
whitespace, line comments and plain block comments right after the opener are skipped before its nested body; an
attribute `@[ name, … ]` (names `inline`, `noinline`, `specialize`); the word `private`.  A slash-dash-dash doc comment, an
attribute and `private` must be followed (after whitespace and comments) by what Lean allows after them: `@[`, `private`,
`def` or, after a doc comment, `structure` (`declNext`); a slash-dash-bang module doc by a command (`cmdNext`), so nano accepts no modifier Lean
rejects.  Scope lines `namespace N`, `section`, `end`, `end N` (`scopeLine`, `nsName`) become marker tokens
(`scopeTok`), which `DsSpec.frame` allows around the whole program (an unnamed section also between two definitions);
the word `open` is rejected, and so is a word Lean does not
accept as an identifier (`KwRes.reserved`: a Lean keyword, or a word starting with `'`).
Anything else (and a digit-led word with a non-digit) is rejected: no `step`, so no `Lexes`. -/
import Nano.Main.Prelude
import Nano.Lexer.KwRes
namespace LexSpec

def isW (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95 || b == 39 || (48 ≤ b && b ≤ 57)
def isD (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
/-- a hex digit [0-9a-fA-F] and its value -/
def isHex (b : UInt8) : Bool := isD b || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)
def hexDig (b : UInt8) : Nat := if isD b then b.toNat - 48 else if 97 ≤ b then b.toNat - 87 else b.toNat - 55

/-- operators, longest first: (bytes, tag).  52: Lean's `f <| x` and its other spelling `f $ x` (Lean wants whitespace
after the `$`; nano: a space); 53: `x |> f`.  Both are removed by the desugaring (`PipeSpec.pipe`);
54: `~~~`, 55: the `.` of `UInt64.add` (no space around it: rule D of LaySpec), both removed by `OpSpec.ops`;
71: `↦`, 73: `λ` (with `fun`, 72: `FunSpec.fnDs`); 100 to 103: `{` `}` `⟨` `⟩` (`DotSpec.dots`, `TypSpec.tyDs`);
108: a space and a `.` (a constructor `.red`); 84: `=~` and `<-`, 85: `:=~`, tokens of Lean's that nano refuses (`PropSpec.one`): `a<-b` is no `a < -b`. -/
def opTable : List (List UInt8 × UInt64) :=
  [([58, 61, 126], 85), ([60, 45], 84), ([38, 38, 38], 26), ([124, 124, 124], 27), ([60, 60, 60], 28), ([62, 62, 62], 29), ([94, 94, 94], 22), ([126, 126, 126], 54), ([226, 134, 146], 17),
   ([58, 61], 9), ([58, 58], 86), ([43, 43], 87), ([61, 62], 19), ([61, 61], 23), ([195, 151], 16), ([60, 124], 52), ([124, 62], 53), ([36, 32], 52),
   ([62, 61], 61), ([60, 61], 62), ([33, 61], 63), ([38, 38], 64), ([124, 124], 65), ([226, 134, 166], 71), ([206, 187], 73),
   ([226, 137, 165], 77), ([226, 137, 164], 78), ([226, 137, 160], 79), ([226, 136, 167], 80), ([226, 136, 168], 81), ([194, 172], 82), ([61, 126], 84),
   ([64, 38], 67), ([35, 91], 162), ([93, 33, 61], 166), ([93, 33, 33], 167), ([93, 33], 163), ([93, 63], 164), ([40], 6), ([41], 7), ([58], 8), ([43], 10), ([45], 11), ([42], 12), ([59], 13), ([44], 15),
   ([124], 18), ([60], 20), ([91], 30), ([93], 31), ([47], 24), ([37], 25), ([62], 60), ([33], 66), ([46], 55), ([61], 83), ([123], 100), ([125], 101),
   ([226, 159, 168], 102), ([226, 159, 169], 103), ([32, 46], 108)]

/-- keywords and prims: (ASCII bytes of def let UInt64 if then else Nat Buf Bytes List UInt8 len' rd len put bnew bsize bget bset bpush, tag);
last, `have`: the same token as `let` (Lean's term `have x := v; b` has the value of `let x := v; b`), and `fun`, 72;
`structure` 105, `where` 106, `inductive` 107 (`TypSpec.tyDs`), `true` 111, `false` 112, `Bool` 113, `deriving` 116 and the classes `DecidableEq` 117, `BEq` 118, `Repr` 119, `Inhabited` 120 (`DotSpec.go`); `String` 89 and `puts` 122 (`StrSpec.strs`). -/
def kwTable : List (List UInt8 × UInt64) :=
  [([100, 101, 102], 1),
   ([108, 101, 116], 2),
   ([85, 73, 110, 116, 54, 52], 3),
   ([105, 102], 32),
   ([116, 104, 101, 110], 33),
   ([101, 108, 115, 101], 34),
   ([78, 97, 116], 35),
   ([66, 117, 102], 36),
   ([66, 121, 116, 101, 115], 4),
   ([76, 105, 115, 116], 37),
   ([85, 73, 110, 116, 56], 38),
   ([85, 73, 110, 116, 51, 50], 96),
   ([65, 114, 114, 97, 121], 97),
   ([66, 121, 116, 101, 65, 114, 114, 97, 121], 98),
   ([108, 101, 110, 39], 39),
   ([114, 100], 40),
   ([108, 101, 110], 41),
   ([112, 117, 116], 42),
   ([98, 110, 101, 119], 43),
   ([98, 115, 105, 122, 101], 44),
   ([98, 103, 101, 116], 45),
   ([98, 115, 101, 116], 46),
   ([98, 112, 117, 115, 104], 47),
   ([104, 97, 118, 101], 2),
   ([102, 117, 110], 72),
   ([119, 104, 101, 114, 101], 106),
   ([115, 116, 114, 117, 99, 116, 117, 114, 101], 105),
   ([105, 110, 100, 117, 99, 116, 105, 118, 101], 107),
   ([116, 114, 117, 101], 111),
   ([102, 97, 108, 115, 101], 112),
   ([66, 111, 111, 108], 113),
   ([100, 101, 114, 105, 118, 105, 110, 103], 116),
   ([68, 101, 99, 105, 100, 97, 98, 108, 101, 69, 113], 117),
   ([66, 69, 113], 118),
   ([82, 101, 112, 114], 119),
   ([73, 110, 104, 97, 98, 105, 116, 101, 100], 120),
   ([83, 116, 114, 105, 110, 103], 89),
   ([112, 117, 116, 115], 122)]

/-- **one tag per spelling**: the tags of `opTable` and `kwTable` are pairwise distinct, except for spellings meant to
share one token, listed here: `$ ` shares 52 with `<|`, `<-` shares 84 with `=~`, `have` shares 2 with `let`.  (`step` also gives `->` the tag 17
of `→`.)  No table tag is a number 5, a name 14, a scope marker 48-51 or a text 88.  A new tag that reuses one is a build error. -/
theorem tags_distinct :
    (((opTable ++ kwTable).filter (fun e => !([[36, 32], [104, 97, 118, 101], [60, 45]] : List (List UInt8)).contains e.1)).map
      Prod.snd).Nodup ∧
    opTable.lookup [36, 32] = opTable.lookup [60, 124] ∧ opTable.lookup [60, 45] = opTable.lookup [61, 126] ∧ kwTable.lookup [104, 97, 118, 101] = kwTable.lookup [108, 101, 116] ∧
    ∀ e ∈ opTable ++ kwTable, e.2 ∉ ([5, 14, 48, 49, 50, 51, 88] : List UInt64) := by
  decide

/-- the scope words `namespace`, `section`, `end`, and `open` (rejected: it can change name resolution) -/
def NS : List UInt8 := [110, 97, 109, 101, 115, 112, 97, 99, 101]
def SEC : List UInt8 := [115, 101, 99, 116, 105, 111, 110]
def END : List UInt8 := [101, 110, 100]
def OPEN : List UInt8 := [111, 112, 101, 110]
/-- the scope words and their `scopeLine` kind -/
def scopeKw : List (List UInt8 × Nat) := [(NS, 0), (SEC, 1), (END, 2)]
/-- words that are dropped: private -/
def dropKw : List (List UInt8) := [[112, 114, 105, 118, 97, 116, 101]]

/-- the rest after the dash-slash closing a block comment; `d` = comments still open inside it -/
def blockEnd : Nat → List UInt8 → Option (List UInt8)
  | _, [] => none
  | _, [_] => none
  | d, c :: c' :: r =>
    if c = 45 ∧ c' = 47 then (if d = 0 then some r else blockEnd (d - 1) r)
    else if c = 47 ∧ c' = 45 then blockEnd (d + 1) r
    else blockEnd d (c' :: r)

/-- Lean's whitespace after a doc-comment opener (fuel `f`): spaces, newlines (CR LF too), dash-dash lines and plain
nested block comments; the rest from the comment body's first byte.  A tab or an isolated CR is an error, as in Lean's
`whitespace` (Lean/Parser/Basic.lean: "tabs are not allowed", "isolated carriage returns are not allowed"); a plain block
comment skips the byte after its opener before its body, as Lean's `whitespace` does (`s.next` before
`finishCommentBlock`), so slash-dash-slash-dash does not nest -/
def docWs : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, c :: r =>
    if c = 32 ∨ c = 10 ∨ (c = 13 ∧ r.head? = some 10) then docWs f r
    else if c = 9 ∨ c = 13 then none
    else if c = 45 ∧ r.head? = some 45 then docWs f (r.dropWhile (· != 10))
    else if c = 47 ∧ r.head? = some 45 ∧ r.tail.head? ≠ some 45 ∧ r.tail.head? ≠ some 33 then
      (blockEnd 0 r.tail.tail).bind (docWs f)
    else some (c :: r)

/-- a scope name nano accepts (Testing/notes/archive/SYNTAX_EXP.md, frame rule): one component, a capital letter,
small letters, then at least one digit, and not starting `Int` or `Float`.  The only root names of this shape (`import
Lean`, all constants; checked on Lean 4.34.1, not re-checked on 4.35.0-rc3) are Int8 Int16 Int32 Int64 Float32, so a
declaration or a name inside such a namespace cannot meet an existing one -/
def nsName : List UInt8 → Bool
  | c :: r =>
    let a := r.takeWhile fun b => 97 ≤ b && b ≤ 122
    let d := r.dropWhile fun b => 97 ≤ b && b ≤ 122
    65 ≤ c && c ≤ 90 && d != [] && d.all isD && !(c :: a == [73, 110, 116]) && !(c :: a == [70, 108, 111, 97, 116])
  | [] => false

/-- the rest of a `namespace` (`k = 0`: a name required), `section` (`k = 1`: no name) or `end` (`k = 2`: a name
optional) line: a space and the name (`nsName`), spaces, then a newline (or CR LF) or the end of the text; the name and
the rest from the newline -/
def scopeLine (k : Nat) (r : List UInt8) : Option (List UInt8 × List UInt8) :=
  let s := r.dropWhile (· == 32)
  let n := s.takeWhile isW
  let e := (s.dropWhile isW).dropWhile (· == 32)
  if (e.head? = none ∨ e.head? = some 10 ∨ (e.head? = some 13 ∧ e.tail.head? = some 10)) ∧
    (if n = [] then k ≠ 0 else k ≠ 1 ∧ r.head? = some 32 ∧ nsName n = true)
  then some (n, e) else none

/-- the attribute names accepted: `inline`, `noinline`, `specialize`, in any order, repeated.  Not `simp` and not `reducible`:
Lean does work for them that fails for some programs (Testing/notes/FE_TRIVIA.md section 7) -/
def attrNames : List (List UInt8) := [[105, 110, 108, 105, 110, 101], [110, 111, 105, 110, 108, 105, 110, 101], [115, 112, 101, 99, 105, 97, 108, 105, 122, 101]]

/-- the contents of `@[` … `]` as Lean's grammar, names from `attrNames`: `name (, name)*`, spaces around; the rest after
the `]`.  `w`: the name being read (reversed); `d`: a name has been read since the start or the last comma -/
def attrEnd : List UInt8 → List UInt8 → Bool → Option (List UInt8)
  | [], _, _ => none
  | b :: r, w, d =>
    if isW b then (if d then none else attrEnd r (b :: w) false)
    else if w ≠ [] ∧ !attrNames.contains w.reverse then none
    else
      let d' := d || w ≠ []
      if b == 32 then attrEnd r [] d'
      else if b == 44 then (if d' then attrEnd r [] false else none)
      else if b == 93 then (if d' then some r else none)
      else none

/-- `w` followed by a non-name byte (or the end) starts `l` -/
def startsWord (w l : List UInt8) : Bool := w.isPrefixOf l && !(((l.drop w.length).head?.map isW).getD false)

/-- the words `def`, `structure`, `inductive`, `private` -/
def DEF : List UInt8 := [100, 101, 102]
def STRUCT : List UInt8 := [115, 116, 114, 117, 99, 116, 117, 114, 101]
def INDU : List UInt8 := [105, 110, 100, 117, 99, 116, 105, 118, 101]
def DERIV : List UInt8 := [100, 101, 114, 105, 118, 105, 110, 103]
def PRIV : List UInt8 := [112, 114, 105, 118, 97, 116, 101]

/-- what may follow a declaration modifier, after Lean's whitespace and comments (`docWs`): `@[` or `structure` (`k = 2`: after a doc
comment), `private` (`k ≥ 1`: after a doc comment or an attribute) or `def` (Lean: docComment? attributes? private? def) -/
def declNext (k : Nat) (l : List UInt8) : Bool :=
  match docWs (l.length + 1) l with
  | some u => (k == 2 && ([64, 91].isPrefixOf u || startsWord STRUCT u || startsWord INDU u)) || (1 ≤ k && startsWord PRIV u) || startsWord DEF u
  | none => false

/-- what may follow a module doc comment (slash-dash-bang), after Lean's whitespace and comments: a command
(slash-dash-dash, slash-dash-bang, `@[`, `private`, `def`, `structure`, `namespace`, `section`, `end`); Lean ends a term at a module doc
comment and then expects a command.  Stricter than Lean: the end of the text is not accepted here -/
def cmdNext (l : List UInt8) : Bool :=
  match docWs (l.length + 1) l with
  | some u => [47, 45].isPrefixOf u || [64, 91].isPrefixOf u || startsWord PRIV u || startsWord DEF u || startsWord STRUCT u || startsWord INDU u ||
      startsWord NS u || startsWord SEC u || startsWord END u
  | none => false

/-- a scope marker: `48`/`49` (opens/closes the scope of a name) with the name's identifier token, `50`/`51` (opens/closes
an unnamed section) -/
def scopeTok (o : Bool) (n : List UInt8) : List UInt64 :=
  if n = [] then [if o then 50 else 51] else (if o then 48 else 49) :: 14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0]

/-- decimal value mod 2^64 -/
def numVal (w : List UInt8) : Nat := w.foldl (fun a b => (a * 10 + (b.toNat - 48)) % 2 ^ 64) 0
/-- the exact decimal value; a numeral of 2^64 or more is rejected (Lean reads it as a Nat, e.g. as fuel,
where nano's value would wrap) -/
def numN (w : List UInt8) : Nat := w.foldl (fun a b => a * 10 + (b.toNat - 48)) 0
/-- Lean's `takeDigitsFn` (Lean/Parser/Basic.lean) on the digits of a word, base `b`: `many (many '_' >> many1 digit)`;
`nd`: a digit is needed (at the start and after a `_`), so the digits are not empty and do not end with `_` -/
def sepOk (b : Nat) : List UInt8 → Bool → Bool
  | [], nd => !nd
  | c :: r, _ => if c = 95 then sepOk b r true else isHex c && decide (hexDig c < b) && sepOk b r false
/-- the exact value of base-`b` digits, `_` skipped (Lean's `decodeNatLitVal?`) -/
def sepN (b : Nat) (d : List UInt8) : Nat := d.foldl (fun a c => if c = 95 then a else a * b + hexDig c) 0
/-- the base and the digits of a digit-led word (Lean's `numberFnAux`, `decodeNatLitVal?`): `0x…` / `0X…` is hex,
`0b…` / `0B…` binary, `0o…` / `0O…` octal, anything else decimal; `0_…` is no numeral (Lean: "ill-formed syntax") -/
def radix : List UInt8 → Option (Nat × List UInt8)
  | 48 :: c :: r =>
    if c = 120 ∨ c = 88 then some (16, r) else if c = 98 ∨ c = 66 then some (2, r)
    else if c = 111 ∨ c = 79 then some (8, r) else if c = 95 then none else some (10, 48 :: c :: r)
  | w => some (10, w)
/-- a numeral (Lean's `numberLit`) with `_` separators and/or a base prefix: digits of its base, `_` only before a digit,
value below 2^64 (as for plain decimals) -/
def numLit (w : List UInt8) : Bool :=
  match radix w with
  | some (b, d) => sepOk b d true && decide (sepN b d < 2 ^ 64)
  | none => false
/-- its value -/
def numV (w : List UInt8) : Nat :=
  match radix w with
  | some (b, d) => sepN b d
  | none => 0

/-- 8 little-endian bytes -/
def le8 (n : Nat) : List UInt64 := (List.range 8).map fun i => ((n / 256 ^ i) % 256).toUInt64

/-- one character of a text or of a character constant, after the opening `"` or `'`: its byte and the rest.  A printable ASCII character other than `\` and the
closing quote `q`, or an escape: `\\ \" \' \n \t \r`, `\xHH` below 80 (from 80 on it is two bytes of UTF-8).  Narrower than Lean: no other byte, no
`\uXXXX`, no line break -/
def chr (q : UInt8) : List UInt8 → Option (UInt8 × List UInt8)
  | 92 :: 120 :: a :: b :: r => if isHex a ∧ isHex b ∧ hexDig a < 8 then some (UInt8.ofNat (16 * hexDig a + hexDig b), r) else none
  | 92 :: e :: r => if e = 92 ∨ e = 34 ∨ e = 39 then some (e, r) else if e = 110 then some (10, r) else if e = 116 then some (9, r) else if e = 114 then some (13, r) else none
  | c :: r => if 32 ≤ c ∧ c ≤ 126 ∧ c ≠ 92 ∧ c ≠ q then some (c, r) else none
  | [] => none
/-- a text up to its closing `"` (fuel `f`), as the words `(1 b)* 0`; no byte 0 (`StrSpec` fills with it) -/
def text : Nat → List UInt8 → Option (List UInt64 × List UInt8)
  | 0, _ => none
  | f + 1, l => if l.head? = some 34 then some ([0], l.tail) else
    (chr 34 l).bind fun (b, r) => if b = 0 then none else (text f r).map fun (w, r') => (1 :: b.toUInt64 :: w, r')
/-- `.toNat` and `.val.toUInt64` -/
def TONAT : List UInt8 := [46, 116, 111, 78, 97, 116]
def TOU64 : List UInt8 := [46, 118, 97, 108, 46, 116, 111, 85, 73, 110, 116, 54, 52]
/-- a character constant after its opening `'`: `'a'.toNat` is `( 97 : Nat )` and `'a'.val.toUInt64` is `( 97 : UInt64 )`; no other use of a character -/
def charNum (l : List UInt8) : Option (List UInt64 × List UInt8) :=
  (chr 39 l).bind fun (b, r) =>
    let s := if TONAT.isPrefixOf r.tail then TONAT else TOU64
    let r' := r.tail.drop s.length
    if r.head? = some 39 ∧ s.isPrefixOf r.tail ∧ ((r'.head?.map isW).getD false) = false ∧ r'.head? ≠ some 33 ∧ r'.head? ≠ some 37
    then some ([6, 5] ++ [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] ++ [8, if s = TONAT then 35 else 3, 7], r') else none

/-- `w%` may be one word in Lean (`value_of%b` is the value of `b`): about 36 words, each of at least 4 letters and none with a digit.  So only a name of at most
3 bytes or with a digit may stand right before `%`.  Testing/nano/v2self/fuzz/wordtok.py checks this against Lean's own table -/
def pctW (w : List UInt8) : Bool := decide (3 < w.length) && !w.any isD

/-- words behind which a `[` is a list also without a space: `if` `then` `else` `match` `with` -/
def noIdx : List (List UInt8) := [[105, 102], [116, 104, 101, 110], [101, 108, 115, 101], [109, 97, 116, 99, 104], [119, 105, 116, 104]]
/-- `get` and `set` may end with a `!` -/
def bang : List (List UInt8) := [[103, 101, 116], [115, 101, 116]]
/-- a `[` that touches the token in front is an index, 165 -/
def idx (l : List UInt8) : List UInt64 × List UInt8 := if l.head? = some 91 then ([165], l.tail) else ([], l)
/-- one lexing step: emitted words and the rest of the input.  A doc comment's text begins directly after its opener (Lean 4.37, Parser/Term.lean,
`docCommentOpen`; Lean 4.35 skipped comments there first), but Lean's whitespace after the opener must still be free of errors -/
def step : List UInt8 → Option (List UInt64 × List UInt8)
  | [] => none
  | c :: r =>
    if (c == 32 && r.head? != some 46) || c == 10 || (c == 13 && r.head? == some 10) then some ([], r)
    else if c == 45 && r.head? == some 45 then some ([], r.tail.dropWhile (· != 10))
    else if c == 45 && r.head? == some 62 then some ([17], r.tail)
    else if c == 47 && r.head? == some 45 then
      (if r.tail.head? == some 45 || r.tail.head? == some 33 then (docWs r.length r.tail.tail).bind fun _ => blockEnd 0 r.tail.tail
       else blockEnd 0 r.tail.tail).bind fun t =>
        if r.tail.head? == some 45 && !declNext 2 t then none
        else if r.tail.head? == some 33 && !cmdNext t then none else some ([], t)
    else if c == 64 && r.head? == some 91 then
      (attrEnd r.tail [] false).bind fun t =>
        if declNext 1 t then some ([], t) else none
    else if c == 34 then (text r.length r).map fun (w, t) => (88 :: w, t)
    else if c == 39 then charNum r
    else if (c == 41 || c == 93) && r.head? == some 91 then some ([if c = 41 then 7 else 31, 165], r.tail)
    else match opTable.find? (fun e => e.1.isPrefixOf (c :: r)) with
      | some (s, k) => some ([k], (c :: r).drop s.length)
      | none =>
        let w := (c :: r).takeWhile isW
        let rest := (c :: r).dropWhile isW
        if isD c then
          if rest.head? = some 91 then none else
          (if w.all isD ∧ numN w < 2 ^ 64 then some (5 :: le8 (numVal w), rest)
           else if numLit w then some (5 :: le8 (numV w), rest) else none)
        else if isW c then
          if w == OPEN || KwRes.reserved w then none
          else match scopeKw.lookup w with
          | some k => (scopeLine k rest).map fun (n, e) => (scopeTok (k != 2) n, e)
          | none =>
            if dropKw.contains w then (if declNext 0 rest then some ([], rest) else none)
            else if rest.head? == some 33 && bang.contains w && ((rest.tail.head?.map fun b => !isW b && b != 33 && b != 63 && b != 61 && b != 91).getD true) then
              some (14 :: (w.flatMap fun b => [1, b.toUInt64]) ++ [1, 33, 0], rest.tail)
            else if rest.head? == some 33 || (rest.head? == some 37 && pctW w) then none   -- `a!` is one name in Lean (`!` may end a name)
            else let (ix, rest) := if noIdx.contains w then ([], rest) else idx rest
              some ((match kwTable.lookup w with
                   | some k => [k]
                   | none => 14 :: (w.flatMap fun b => [1, b.toUInt64]) ++ [0]) ++ ix, rest)
        else none

inductive Lexes : List UInt8 → List UInt64 → Prop
  | nil : Lexes [] []
  | cons {l e r t} : step l = some (e, r) → Lexes r t → Lexes l (e ++ t)

end LexSpec

