/- Nano/Lexer/LaySpec: **Lean's layout (offside) rules on the raw source**, the SPECIFICATION of C's layout check
(`C.l10`, Nano/Lexer/Lay.lean; `l10_eq` in Nano/Lexer/LaySound.lean).  A byte scanner: columns count codepoints
(Lean's column: UTF-8 continuation bytes add nothing); comments (`--` lines, nested block comments, doc comments with
Lean's whitespace skip after the opener) are trivia.  Every rule only REJECTS (nano stays a subset of Lean) and is at
least as strict as the Lean rule it stands for (Lean/Parser/Term.lean, 4.35.0-rc3: `argument` =
`checkWsBefore >> checkColGt >> …`; `let` = `withPosition ("let" letDecl) optSemicolon term`; `matchAlts` =
`withPosition (many1Indent matchAlt)`, `matchAlt`'s right-hand side `checkColGe`; parentheses `withoutPosition`).
Saved positions (Lean's `withPosition`), each with the paren depth it was saved at: the declaration's first token (its
first modifier: doc comment, `@[`, `private`, or `def`; depth 0), each open `let` (from the `let` to its `;`), each
open match's first `|` (a term `match`, or the arms of a fuel def; up to the `)` of its depth, the next declaration,
or the end of the text).  Only the positions of the current paren depth apply (parentheses reset them in Lean).
* R1 (`checkColGt` of an argument): a token that can be an argument (an identifier, number, `(` or `[`) right after
  one that an argument can follow (an identifier, number, `)` or `]`) is right of every position of its depth.
  Keywords (`if then else let have match with`), operators, `:=`, `=>`, `,` are never arguments (Lean checks no column
  there), so e.g. `else`, `+ b` or a `let` value on the `let`'s column are fine; the operand after them is not an
  argument either, but the arguments that follow it are.  Stricter than Lean: all positions of the depth, not only
  the innermost.
* R2 (`many1Indent` of alternatives): an arm `|` is at or right of its match's first `|`.  A `|` belongs to the
  innermost open match at its depth when that is the top position (as `Dsg` desugars them); otherwise (a fuel def's
  first arm) it opens a match.  `||`, `|||` are operators.  So are the pipeline operators `|>` and `<|` (their `|` is no arm;
  `<<<` is read first, as the lexer does).
* R3 (`checkColGe` of an alternative's right-hand side): the token after `=>` is at or right of its match's first `|`.
* W (`checkWsBefore` of an argument): a token that can be an argument does not touch (no whitespace or comment
  between) a preceding identifier, number, `)` or `]`.
* CR (not Lean's, stricter): a line feed follows every carriage return, also in comments (`crLf`).
* Q: a text `".."` and a character constant `'a'` are one token that can be an argument and that an argument can follow; it stands on one line.
* D (a `.` in a name): the `.` of `UInt64.add` touches the word before it and a word after it.  A `.` that does not touch the token
  before it starts a constructor `.red`: it touches a word after it and is an argument (R1); it does not touch a word before it
  (`else.red` is one name in Lean).  After a token that an argument can follow
  it needs a space before it (the lexer's token 108), and it starts no `let` body (NL).
* F (fields).  In `{ x := a, y := b }`, and after the `with` of `{ p with … }`, the first field's column is a saved position of the
  brace's depth (Lean: `sepByIndent` saves it), and every field after a `,` is at or right of it.  After `structure P where`
  the first field is right of the declaration's column and saves its own; the word after a field's type is the next
  field and stands on exactly this column (Lean: `manyIndent`; further right it would be an argument of the type, further
  left the declaration has ended).  Only `UInt8` is no field's name (it is a keyword of nano's): in `o : List UInt8` it is an
  argument (R1), and so is the word after `Option`, on the same line.  Brackets `{ }`, `⟨ ⟩` are otherwise read as `( )`.
* NL (`let` = `… optSemicolon term`, `optSemicolon` = `";" <|> checkLinebreakBefore`): a `let` without `;` whose body
  starts on a new line.  A token starts the body of the innermost open `let` of its depth (`nlR`) when it is the first
  token of its line, follows a token an argument can follow, and cannot continue the value: it is `if`, `let` or
  `match` (never an argument), or it can be an argument but is at or left of the innermost saved position (Lean's
  `checkColGt` fails, so the application ends; a match above the `let` ends with it).  The scan closes that `let`
  there, as at a `;`, and reports the byte offset (`sites`): the lexer puts a `;` token before each such token
  (`LexSpec.LexesN`, Nano/Lexer/NlSpec.lean).
* S: a `;` closes a `let` of its depth (each `;` and each NL body start closes exactly one `let`, so a text with as
  many `;` as `let` tokens has no NL body start). -/
import Nano.Lexer.Lex2Spec
namespace LaySpec

/-- the byte at `i` (0 past the end) -/
def byte (x : List UInt8) (i : Nat) : Nat := (x.getD i 0).toNat

/-- the column width of a byte: 0 for a UTF-8 continuation byte -/
def cw (c : Nat) : Nat := if 127 < c then (if c < 192 then 0 else 1) else 1

/-- the end of the word (`LexSpec.isW` bytes) at `i` -/
def wordEnd : Nat → List UInt8 → Nat → Nat
  | 0, _, i => i
  | f + 1, x, i => if i < x.length then (if LexSpec.isW (x.getD i 0) then wordEnd f x (i + 1) else i) else i

/-- the first byte `b` (or the end) at or after `i` -/
def findB : Nat → List UInt8 → Nat → Nat → Nat
  | 0, _, i, _ => i
  | f + 1, x, i, b => if i < x.length then (if byte x i == b then i else findB f x (i + 1) b) else i

/-- the end of a text or a character constant, from after its opening quote `q`: after the closing one.  A `\` takes the next byte with it (`LexSpec.chr`; the lexer
checks what stands between) -/
def quo : Nat → List UInt8 → Nat → Nat → Nat
  | 0, _, i, _ => i
  | f + 1, x, i, q => if i < x.length then (if byte x i == 92 then quo f x (i + 2) q else if byte x i == q then i + 1 else quo f x (i + 1) q) else i

/-- a block comment's body at nesting `d` (from after its opener): the position after its closer, the column there,
and whether a newline was crossed (`nl`, kept if already set) -/
def blk : Nat → List UInt8 → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, i, _, c, nl => (i, c, nl)
  | f + 1, x, i, d, c, nl =>
    if i < x.length then
      if byte x i == 45 then
        if byte x (i + 1) == 47 then (if d == 0 then (i + 2, c + 2, nl) else blk f x (i + 2) (d - 1) (c + 2) nl)
        else blk f x (i + 1) d (c + 1) nl
      else if byte x i == 47 then
        if byte x (i + 1) == 45 then blk f x (i + 2) (d + 1) (c + 2) nl else blk f x (i + 1) d (c + 1) nl
      else if byte x i == 10 then blk f x (i + 1) d 0 true
      else blk f x (i + 1) d (c + cw (byte x i)) nl
    else (i, c, nl)

/-- after a doc opener, Lean skips whitespace, `--` lines and plain block comments before the body (`LexSpec.docWs`) -/
def pre : Nat → List UInt8 → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, i, c, nl => (i, c, nl)
  | f + 1, x, i, c, nl =>
    if i < x.length then
      if byte x i == 32 then pre f x (i + 1) (c + 1) nl
      else if byte x i == 13 then pre f x (i + 1) (c + 1) nl
      else if byte x i == 10 then pre f x (i + 1) 0 true
      else if byte x i == 45 then (if byte x (i + 1) == 45 then pre f x (findB x.length x (i + 2) 10) c nl else (i, c, nl))
      else if byte x i == 47 then
        if byte x (i + 1) == 45 then
          if byte x (i + 2) == 45 then (i, c, nl)
          else if byte x (i + 2) == 33 then (i, c, nl)
          else
            let r := blk x.length x (i + 2) 0 (c + 2) nl
            pre f x r.1 r.2.1 r.2.2
        else (i, c, nl)
      else (i, c, nl)
    else (i, c, nl)

/-- a saved position: paren depth, kind (0: a match before its first `|`, 1: a match at its first `|`'s column,
2: an open `let` at its column, 3: a list of fields at the first one's column), column -/
abbrev Pos := Nat × Nat × Nat

/-- 1 + the rightmost column saved at paren depth `d` (0: none); positions are saved innermost first and their depths
never decrease towards the top, so those of depth `d` are the top segment -/
def lim (d : Nat) : List Pos → Nat
  | [] => 0
  | (e, k, c) :: r => if e == d then max (if k == 0 then 0 else c + 1) (lim d r) else 0

/-- the scanner's state -/
structure St where
  /-- the column -/
  col : Nat
  /-- no token yet on this line -/
  bol : Bool
  /-- the previous token: 1 an identifier, number, `)` or `]` (what an argument can follow), 2 `=>`,
  3 a token before a field: `{`, `where`, and a `with` or `,` of a `{ }`; 4 `Option`: its argument follows on the same line; 0 other -/
  pk : Nat
  /-- `pk = 1` and nothing (no whitespace, no comment) after that token -/
  adj : Bool
  /-- the previous token is a declaration modifier or `def` -/
  hdr : Bool
  /-- 1 + the declaration's column (0: none) -/
  dcol : Nat
  /-- the paren depth -/
  depth : Nat
  /-- the saved positions, innermost first -/
  ps : List Pos
  ok : Bool

/-- R1: an argument (after `pk = 1`) is right of every position of its paren depth (the declaration's: depth 0) -/
def r1 (s : St) : Bool :=
  (s.pk != 4 || !s.bol) && ((s.pk != 1 && s.pk != 4) || ((s.depth != 0 || decide (s.dcol ≤ s.col)) && decide (lim s.depth s.ps ≤ s.col)))

/-- R3: the token after `=>` is at or right of its match's first `|` -/
def rhs (s : St) : Bool :=
  s.pk != 2 || match s.ps with
    | (d, 1, c) :: _ => d != s.depth || decide (c ≤ s.col)
    | _ => true

/-- a token; `arg`: it can be an argument (an identifier, a number, `(`, `[`): R1 and W; `te`: an argument can follow
it (an identifier, a number, `)`, `]`); `c`: the column after it -/
def tok (s : St) (arg te : Bool) (c : Nat) : St :=
  { s with ok := s.ok && rhs s && (!arg || (r1 s && !s.adj)), bol := false, pk := if te then 1 else 0, adj := te,
           hdr := false, col := c }

/-- a declaration modifier or `def` (the first one sets the declaration's column) -/
def hdrTok (s : St) (c : Nat) : St :=
  { s with dcol := if s.hdr then s.dcol else s.col + 1, depth := 0, ps := [], bol := false, pk := 0, adj := false,
           hdr := true, col := c }

/-- a scope line's first word (`end`, `namespace`, `section`) -/
def scopeTok (s : St) (c : Nat) : St :=
  { s with dcol := 0, depth := 0, ps := [], bol := false, pk := 0, adj := false, hdr := false, col := c }

/-- an operator (Lean's trailing parsers check no column; a prefix operator may be the token after `=>`: R3); `k`: 2 for
`=>` -/
def opTok (s : St) (k c : Nat) : St := { s with ok := s.ok && rhs s, bol := false, pk := k, adj := false, hdr := false, col := c }

/-- the bytes `a`, `b` after a `.` start a name, or are Lean's field index: one digit from 1 to 9 (Lean: no `p.01`; nano: no `p.10`) -/
def afterDot (a b : UInt8) : Bool := LexSpec.isW a && (!LexSpec.isD a || (a != 48 && !LexSpec.isW b))

/-- an arm `|` (R2): the top position is its match (then the first `|` sets the match's column, a later one is
checked), or it opens one -/
def bar (s : St) : St :=
  let g := opTok s 0 (s.col + 1)
  match s.ps with
  | (d, k, c) :: r =>
    if d == s.depth then
      if k == 0 then { g with ps := (d, 1, s.col) :: r }
      else if k == 1 then { g with ok := g.ok && decide (c ≤ s.col) }
      else { g with ps := (s.depth, 1, s.col) :: s.ps }
    else { g with ps := (s.depth, 1, s.col) :: s.ps }
  | [] => { g with ps := [(s.depth, 1, s.col)] }

/-- `)` drops the positions of its depth (they are on top) -/
def popTo (d : Nat) : List Pos → List Pos
  | (e, k, c) :: r => if d ≤ e then popTo d r else (e, k, c) :: r
  | [] => []

/-- `;` closes the innermost `let` of depth `d` and the matches opened in its value (above it) -/
def popLet (d : Nat) : List Pos → Option (List Pos)
  | (e, k, _) :: r => if e == d then (if k == 2 then some r else popLet d r) else none
  | [] => none

/-- the positions from the innermost list of fields of depth `d` on (a `,` ends the matches of the field before it) -/
def popFld (d : Nat) : List Pos → Option (List Pos)
  | (e, k, c) :: r => if e == d then (if k == 3 then some ((e, k, c) :: r) else popFld d r) else none
  | [] => none

/-- a `,` (F) -/
def comma (s : St) : St :=
  match popFld s.depth s.ps with
  | some r => { opTok s 3 (s.col + 1) with ps := r }
  | none => opTok s 0 (s.col + 1)

/-- the column of the list of fields that the scan is directly in -/
def topFld (s : St) : Option Nat :=
  match s.ps with
  | (d, k, c) :: _ => if d == s.depth && k == 3 then some c else none
  | [] => none

/-- the word `with` (F): the fields of `{ p with … }` start anew -/
def withTok (s : St) (c : Nat) : St :=
  match topFld s with
  | some _ => { tok s false false c with ps := s.ps.tail, pk := 3 }
  | none => tok s false false c

/-- a word that is a field's name (F); `b`: its column is allowed -/
def fldTok (s : St) (c : Nat) (b : Bool) : St :=
  let t := tok { s with pk := 0 } true true c
  { t with ok := t.ok && b }

/-- an identifier, a number or a type name: a field's name (F) or a token that can be an argument -/
def nameTok (s : St) (c : Nat) : St :=
  match topFld s with
  | some b =>
    if s.pk == 3 then fldTok s c (decide (b ≤ s.col))
    else if s.pk == 1 && s.depth == 0 then fldTok s c (s.col == b)
    else tok s true true c
  | none =>
    if s.pk == 3 then
      { fldTok s c (s.depth != 0 || decide (s.dcol ≤ s.col)) with ps := (s.depth, 3, s.col) :: s.ps }
    else tok s true true c

/-- an opening bracket `(` `{` `⟨` at byte `i`: its length in bytes, else 0; `)` `}` `⟩` likewise -/
def openW (x : List UInt8) (i : Nat) : Nat :=
  if byte x i == 40 || byte x i == 123 then 1
  else if byte x i == 226 && byte x (i + 1) == 159 && byte x (i + 2) == 168 then 3 else 0
def closeW (x : List UInt8) (i : Nat) : Nat :=
  if byte x i == 41 || byte x i == 125 then 1
  else if byte x i == 226 && byte x (i + 1) == 159 && byte x (i + 2) == 169 then 3 else 0

/-- an argument-capable token here is not an argument of the innermost term: it is at or left of the innermost saved
position (a match's first `|` or a `let`) -/
def topLe (s : St) : Bool :=
  match s.ps with
  | (_, k, c) :: _ => k != 0 && decide (s.col ≤ c)
  | [] => false

/-- NL: the positions left when the token at the scan starts the body of a `let` without `;` (`kw`: the token is
`if`, `let` or `match`; else it can be an argument): the first token of its line, after a token an argument can
follow, with a `let` open at its depth -/
def nlR (s : St) (kw : Bool) : Option (List Pos) :=
  if s.bol && s.pk == 1 then
    match popLet s.depth s.ps with
    | some r => if kw || topLe s then some r else none
    | none => none
  else none

/-- the state before such a token: the `let` is closed, and the token follows no argument-taking token -/
def nl (s : St) (kw : Bool) : St :=
  match nlR s kw with
  | some r => { s with ps := r, pk := 0 }
  | none => s

/-- a `.` (D): of `UInt64.add`, right after a token an argument can follow, or of `.red`; `w`: a word starts right after it; `b`,
`a`: a space, a word is right before it -/
def dotTok (s : St) (w b a : Bool) : St :=
  let t := if s.adj then opTok s 0 (s.col + 1) else tok s true false (s.col + 1)
  { t with ok := t.ok && (w && (s.adj || (!a && ((s.pk != 1 || b) && !(nlR s false).isSome)))) }

/-- the result of a scan (accepted, the NL body starts) with offset `i` added when `b` -/
def con (b : Bool) (i : Nat) (r : Bool × List Nat) : Bool × List Nat := if b then (r.1, i :: r.2) else r

open LexSpec in
/-- whether a word can start a `let` body (NL), and as what: 0 no (a header, a scope word, `then`, `else`, `with`),
1 a keyword (`if`, `let`, `have`, `match`), 2 an argument-capable word -/
def wordNl (x : List UInt8) (i j : Nat) : Nat :=
  let w := (x.drop i).take (j - i)
  if w = DEF ∨ w = PRIV then 0
  else if w = END ∨ w = NS ∨ w = SEC then 0
  else if w = [109, 97, 116, 99, 104] then 1
  else if w = [108, 101, 116] then 1
  else if w = [104, 97, 118, 101] then 1
  else if w = [105, 102] then 1
  else if w = [116, 104, 101, 110] ∨ w = [101, 108, 115, 101] ∨ w = [119, 105, 116, 104] then 0
  else 2

/-- NL for the word from `i` to `j`: the new positions, if it starts a `let` body -/
def nlW (x : List UInt8) (i j : Nat) (s : St) : Option (List Pos) :=
  if wordNl x i j == 0 then none else nlR s (wordNl x i j == 1)

/-- the state before the word (`nl`) -/
def nlS (x : List UInt8) (i j : Nat) (s : St) : St :=
  match nlW x i j s with
  | some r => { s with ps := r, pk := 0 }
  | none => s

open LexSpec in
/-- the word from `i` to `j`: a header (`def`, `structure`, `inductive`, `private`; `deriving` like one: it may stand in column 0), a scope word (at a line start), a keyword (not an argument; `match` and `let`
save a position), or an identifier / number / type name -/
def word (x : List UInt8) (i j : Nat) (s : St) : St :=
  let w := (x.drop i).take (j - i)
  let c := s.col + (j - i)
  if w = DEF ∨ w = PRIV ∨ w = STRUCT ∨ w = INDU ∨ w = DERIV then hdrTok s c
  else if s.bol ∧ (w = END ∨ w = NS ∨ w = SEC) then scopeTok s c
  else if w = [109, 97, 116, 99, 104] then { tok s false false c with ps := (s.depth, 0, 0) :: s.ps }
  else if w = [108, 101, 116] then { tok s false false c with ps := (s.depth, 2, s.col) :: s.ps }
  else if w = [104, 97, 118, 101] then { tok s false false c with ps := (s.depth, 2, s.col) :: s.ps }
  else if w = [105, 102] ∨ w = [116, 104, 101, 110] ∨ w = [101, 108, 115, 101] then tok s false false c
  else if w = [119, 105, 116, 104] then withTok s c
  else if w = [119, 104, 101, 114, 101] then { tok s false false c with pk := 3 }
  else if w = [85, 73, 110, 116, 56] then tok s true true c
  else if w = [79, 112, 116, 105, 111, 110] then { nameTok s c with pk := 4 }
  else nameTok s c

/-- the scan from byte `i`: accepted, and the offsets of the NL body starts from `i` on -/
def go : Nat → List UInt8 → Nat → St → Bool × List Nat
  | 0, x, i, s => (if i < x.length then false else s.ok, [])
  | f + 1, x, i, s =>
    if i < x.length then
      let c := byte x i
      if c == 10 then go f x (i + 1) { s with col := 0, bol := true, adj := false }
      else if c == 32 then go f x (i + 1) { s with col := s.col + 1, adj := false }
      else if c == 13 then go f x (i + 1) { s with col := s.col + 1, adj := false }
      else if c == 45 then
        if byte x (i + 1) == 45 then go f x (findB x.length x (i + 2) 10) { s with adj := false }
        else go f x (i + 1) (opTok s 0 (s.col + 1))
      else if c == 47 then
        if byte x (i + 1) == 45 then
          if byte x (i + 2) == 45 then
            -- a doc comment: a declaration modifier; Lean's whitespace skip, then its body
            let p := pre x.length x (i + 3) (s.col + 3) false
            let r := blk x.length x p.1 0 p.2.1 p.2.2
            go f x r.1 (hdrTok s r.2.1)
          else if byte x (i + 2) == 33 then
            -- a module doc: trivia
            let p := pre x.length x (i + 3) (s.col + 3) false
            let r := blk x.length x p.1 0 p.2.1 p.2.2
            go f x r.1 { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false }
          else
            let r := blk x.length x (i + 2) 0 (s.col + 2) false
            go f x r.1 { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false }
        else go f x (i + 1) (opTok s 0 (s.col + 1))
      else if c == 124 then
        if byte x (i + 1) == 124 then
          (if byte x (i + 2) == 124 then go f x (i + 3) (opTok s 0 (s.col + 3)) else go f x (i + 2) (opTok s 0 (s.col + 2)))
        else if byte x (i + 1) == 62 then go f x (i + 2) (opTok s 0 (s.col + 2))
        else go f x (i + 1) (bar s)
      else if c == 60 then
        if byte x (i + 1) == 60 then
          (if byte x (i + 2) == 60 then go f x (i + 3) (opTok s 0 (s.col + 3)) else go f x (i + 1) (opTok s 0 (s.col + 1)))
        else if byte x (i + 1) == 124 then go f x (i + 2) (opTok s 0 (s.col + 2))
        else go f x (i + 1) (opTok s 0 (s.col + 1))
      else if c == 64 then
        if byte x (i + 1) == 91 then
          -- an attribute `@[ … ]` (to its `]`, `LexSpec.attrEnd`): a declaration modifier
          let j := findB x.length x (i + 2) 93
          go f x (j + 1) (hdrTok s (s.col + (j + 1 - i)))
        else go f x (i + 1) (opTok s 0 (s.col + 1))
      else if c == 34 || c == 39 then
        -- a text or a character constant: a token that can be an argument
        let j := quo x.length x (i + 1) c
        con (nlR s false).isSome i (go f x j (tok (nl s false) true true (s.col + (j - i))))
      else if openW x i != 0 then
        con (nlR s false).isSome i
          (go f x (i + openW x i) { tok (nl s false) true false (s.col + 1) with
            depth := s.depth + 1, pk := if c == 123 then 3 else 0 })
      else if closeW x i != 0 then
        go f x (i + closeW x i) { tok s false true (s.col + 1) with depth := s.depth - 1, ps := popTo s.depth s.ps }
      else if c == 44 then go f x (i + 1) (comma s)
      else if c == 91 then con (nlR s false).isSome i (go f x (i + 1) (tok (nl s false) true false (s.col + 1)))
      else if c == 93 then go f x (i + 1) (tok s false true (s.col + 1))
      else if c == 59 then
        go f x (i + 1) { tok s false false (s.col + 1) with
          ps := (popLet s.depth s.ps).getD s.ps, ok := (tok s false false (s.col + 1)).ok && (popLet s.depth s.ps).isSome }
      else if c == 61 then
        (if byte x (i + 1) == 62 then go f x (i + 2) (opTok s 2 (s.col + 2)) else go f x (i + 1) (opTok s 0 (s.col + 1)))
      else if c == 46 then go f x (i + 1) (dotTok s (afterDot (x.getD (i + 1) 0) (x.getD (i + 2) 0)) (i != 0 && byte x (i - 1) == 32) (i != 0 && LexSpec.isW (x.getD (i - 1) 0)))
      else if LexSpec.isW (x.getD i 0) then
        let j := wordEnd x.length x i
        con (nlW x i j s).isSome i (go f x j (word x i j (nlS x i j s)))
      else go f x (i + 1) (opTok s 0 (s.col + cw c))
    else (s.ok, [])

/-- a line feed follows every carriage return.  Stricter than Lean, which takes a lone one inside a comment as any other byte; many editors begin a new line there, so the reader would
see code where the compiler sees a comment (the owner, 2026-12-31) -/
def crLf : List UInt8 → Bool
  | [] => true
  | c :: r => (c != 13 || r.head? == some 10) && crLf r

/-- the verdict of the scan -/
def scanOk (x : List UInt8) : Bool := (go x.length x 0 ⟨0, true, 0, false, false, 0, 0, [], true⟩).1

/-- **the layout check** of a source text -/
def layOk (x : List UInt8) : Bool := crLf x && scanOk x

/-- the byte offsets of the tokens that start the body of a `let` without `;` (NL), in text order -/
def sites (x : List UInt8) : List Nat := (go x.length x 0 ⟨0, true, 0, false, false, 0, 0, [], true⟩).2

end LaySpec
