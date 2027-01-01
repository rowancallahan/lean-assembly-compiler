/- Nano/Lexer/Lay: C's LAYOUT check `l10` on the raw source (Lean's offside rules; specification `LaySpec.layOk`,
Nano/Lexer/LaySpec.lean; soundness Nano/Lexer/LaySound.lean).  1: the text passes, 0: rejected.  The driver runs it
first: `m x = if l10 x == 1 then g41 x (…) else [ ]`.
State Buf `h`: 0 column, 1 at a line start, 2 previous token kind (1: an identifier / number / `)` / `]`, 2: `=>`,
3: a field comes next, 0: other), 3 that token touches this one, 4 previous token is a declaration modifier, 5 1 + declaration column,
6 paren depth, 7 ok, 8 number of saved positions; position e at 9 + 4 e: depth, kind (0 match before its first
`|`, 1 match at its first `|`, 2 let, 3 fields), column, 1 + rightmost column saved at its depth up to it (`LaySpec.lim`).
The scan `l9` also collects, in the Buf `o`, the byte offsets of the tokens that start the body of a `let` without `;`
(`LaySpec.sites`); it returns `o` with the verdict pushed last.  `s10` is the lexer: the raw lexer `s43` when the
tokens already have as many `;` as `let`, else the lexer loop `s9` putting a `;` token before the token at each of
those offsets (`LexSpec.LexesN`, Nano/Lexer/NlSpec.lean). -/
import Nano.Lexer.Lex2
set_option linter.unusedVariables false
namespace C

-- the column width of a byte (0: a UTF-8 continuation byte)
def l2 (c : UInt64) : UInt64 := if 127 < c then if c < 192 then 0 else 1 else 1

-- a block comment's body at nesting d from i: (end, (column, newline seen))
def l3 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × (UInt64 × UInt64)
  | 0, x, i, d, c, w => (i, (c, w))
  | n + 1, x, i, d, c, w =>
    if i < len x then
      if rd x i == 45 then
        if rd x (i + 1) == 47 then (if d == 0 then (i + 2, (c + 2, w)) else l3 n x (i + 2) (d - 1) (c + 2) w)
        else l3 n x (i + 1) d (c + 1) w
      else if rd x i == 47 then
        if rd x (i + 1) == 45 then l3 n x (i + 2) (d + 1) (c + 2) w else l3 n x (i + 1) d (c + 1) w
      else if rd x i == 10 then l3 n x (i + 1) d 0 1
      else l3 n x (i + 1) d (c + l2 (rd x i)) w
    else (i, (c, w))

-- after a doc opener: Lean's whitespace, dash-dash lines and plain block comments: (body start, (column, newline seen))
def l4 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 × (UInt64 × UInt64)
  | 0, x, i, c, w => (i, (c, w))
  | n + 1, x, i, c, w =>
    if i < len x then
      if rd x i == 32 then l4 n x (i + 1) (c + 1) w
      else if rd x i == 13 then l4 n x (i + 1) (c + 1) w
      else if rd x i == 10 then l4 n x (i + 1) 0 1
      else if rd x i == 45 then (if rd x (i + 1) == 45 then l4 n x (s12 (len' x) x (i + 2) 10) c w else (i, (c, w)))
      else if rd x i == 47 then
        if rd x (i + 1) == 45 then
          if rd x (i + 2) == 45 then (i, (c, w))
          else if rd x (i + 2) == 33 then (i, (c, w))
          else
            let (j, z) := l3 (len' x) x (i + 2) 0 (c + 2) w;
            let (c1, w1) := z;
            l4 n x j c1 w1
        else (i, (c, w))
      else (i, (c, w))
    else (i, (c, w))

-- 1 + rightmost column saved at depth d (the top positions of that depth)
def l5 (h : Buf) (d : UInt64) : UInt64 :=
  let s := bget h 8;
  if s == 0 then 0 else if bget h (5 + 4 * s) == d then bget h (8 + 4 * s) else 0

-- save a position (depth d, kind k, column c); the Buf grows by whole positions, so slot j exists or j = size
def l6 (h : Buf) (d k c : UInt64) : Buf :=
  let s := bget h 8;
  let b := l5 h d;
  let o := if k == 0 then 0 else c + 1;
  let m := if b < o then o else b;
  let j := 9 + 4 * s;
  if j < bsize h then bset (bset (bset (bset (bset h j d) (j + 1) k) (j + 2) c) (j + 3) m) 8 (s + 1)
  else bset (bpush (bpush (bpush (bpush h d) k) c) m) 8 (s + 1)

-- drop the positions of depth d or deeper
def l7 : Nat → Buf → UInt64 → Buf
  | 0, h, d => h
  | n + 1, h, d =>
    let s := bget h 8;
    if s == 0 then h else if bget h (5 + 4 * s) < d then h else l7 n (bset h 8 (s - 1)) d

-- the number of positions up to the innermost one of kind m and depth d, among the top s (0: none)
def l8 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, m, d, s => 0
  | n + 1, h, m, d, s =>
    if s == 0 then 0
    else if bget h (5 + 4 * s) == d then (if bget h (6 + 4 * s) == m then s else l8 n h m d (s - 1))
    else 0

-- R1: an argument is right of every position saved at its depth (the declaration's at depth 0)
def l11 (h : Buf) : UInt64 :=
  let p := bget h 2;
  if (if p == 4 then bget h 1 else 0) == 1 then 0
  else if (if p == 4 then 1 else p) == 1 then
    if bget h 6 == 0 then (if bget h 0 < bget h 5 then 0 else if bget h 0 < l5 h 0 then 0 else 1)
    else if bget h 0 < l5 h (bget h 6) then 0 else 1
  else 1

-- an alternative's right-hand side starts at or right of its match's first `|`
def l12 (h : Buf) : UInt64 :=
  if bget h 2 == 2 then
    let s := bget h 8;
    if s == 0 then 1
    else if bget h (6 + 4 * s) == 1 then
      if bget h (5 + 4 * s) == bget h 6 then (if bget h 0 < bget h (7 + 4 * s) then 0 else 1) else 1
    else 1
  else 1

-- a token; a: it can start an argument (R1, W); t: an argument can follow it; c: the column after it
def l13 (h : Buf) (a t c : UInt64) : Buf :=
  let v := if bget h 7 == 0 then 0 else if l12 h == 0 then 0
    else if a == 1 then (if l11 h == 0 then 0 else if bget h 3 == 1 then 0 else 1) else k1;
  bset (bset (bset (bset (bset (bset h 7 v) 1 0) 2 t) 3 t) 4 0) 0 c

-- a declaration header token (the first one sets the declaration column); c: the column after it
def l14 (h : Buf) (c : UInt64) : Buf :=
  let e := if bget h 4 == 1 then bget h 5 else bget h 0 + 1;
  bset (bset (bset (bset (bset (bset (bset (bset h 5 e) 6 0) 8 0) 1 0) 2 0) 3 0) 4 1) 0 c

-- a scope line's first word
def l15 (h : Buf) (c : UInt64) : Buf :=
  bset (bset (bset (bset (bset (bset (bset (bset h 5 0) 6 0) 8 0) 1 0) 2 0) 3 0) 4 0) 0 c

-- an operator (R3: a prefix operator may be the token after `=>`); k: the kind it leaves (2 for `=>`); c: the column
-- after it
def l16 (h : Buf) (k c : UInt64) : Buf :=
  bset (bset (bset (bset (bset (bset h 7 (if bget h 7 == 0 then 0 else if l12 h == 0 then 0 else 1)) 1 0) 2 k) 3 0) 4 0) 0 c

-- the bytes a, b after a `.`: a name, or one digit from 1 to 9
def l37 (a b : UInt64) : UInt64 :=
  if s0 a == 0 then 0 else if a < 48 then 1 else if a < 58 then (if a == 48 then 0 else if s0 b == 0 then 1 else 0) else 1

-- a `.` (D): of `UInt64.add`, or of `.red`; w: 1 when a word starts right after it, b: 1 when a space is right before it,
-- p: 1 when a word is right before it, r: 0 when it starts no `let` body (l21)
def l25 (h : Buf) (w b r p : UInt64) : Buf :=
  let a := bget h 3;
  let c := bget h 0 + 1;
  let z := if w == 0 then 0 else if a == 1 then 1 else if p == 1 then 0 else if r == 0 then (if bget h 2 == 1 then b else 1) else 0;
  let g := if a == 1 then l16 h 0 c else l13 h 1 0 c;
  if z == 1 then g else bset g 7 0

-- an arm `|` (R2)
def l17 (h : Buf) : Buf :=
  let s := bget h 8;
  let c := bget h 0;
  let d := bget h 6;
  let e := bget h (5 + 4 * s);
  let k := bget h (6 + 4 * s);
  let b := bget h (7 + 4 * s);
  let g := l16 h 0 (c + 1);
  if s == 0 then l6 g d 1 c
  else if e == d then
    if k == 0 then l6 (bset g 8 (s - 1)) d 1 c
    else if k == 1 then (if c < b then bset g 7 0 else g)
    else l6 g d 1 c
  else l6 g d 1 c

-- 1: the bytes i .. j are `match`, 2: `with`, 0: neither
def l18 (x : List UInt8) (i j : UInt64) : UInt64 :=
  if j - i == 5 then
    if rd x i == 109 then if rd x (i + 1) == 97 then if rd x (i + 2) == 116 then if rd x (i + 3) == 99 then if rd x (i + 4) == 104 then 1 else 0 else 0 else 0 else 0 else 0
  else if j - i == 4 then
    if rd x i == 119 then if rd x (i + 1) == 105 then if rd x (i + 2) == 116 then if rd x (i + 3) == 104 then 2 else 0 else 0 else 0 else 0
  else 0

-- 1: the top position is a list of fields of this depth
def l29 (h : Buf) : UInt64 :=
  let s := bget h 8;
  if s == 0 then 0 else if bget h (5 + 4 * s) == bget h 6 then (if bget h (6 + 4 * s) == 3 then 1 else 0) else 0

-- a field's name; b: 0 if its column is wrong
def l30 (h : Buf) (c b : UInt64) : Buf :=
  let g := l13 (bset h 2 0) 1 1 c;
  if b == 0 then bset g 7 0 else g

-- an identifier, number or type name: a field's name or an argument
def l31 (h : Buf) (c : UInt64) : Buf :=
  let a := bget h 0;
  let d := bget h 6;
  let p := bget h 2;
  let f := bget h (7 + 4 * bget h 8);
  if l29 h == 1 then
    if p == 3 then l30 h c (if a < f then 0 else 1)
    else if p == 1 then (if d == 0 then l30 h c (if a == f then 1 else 0) else l13 h 1 1 c)
    else l13 h 1 1 c
  else if p == 3 then l6 (l30 h c (if d == 0 then (if a < bget h 5 then 0 else 1) else 1)) d 3 a
  else l13 h 1 1 c

-- a word that is neither a header nor a scope word: a keyword (`match`/`let` save a position) or an argument
def l20 (h : Buf) (k q c : UInt64) : Buf :=
  let d := bget h 6;
  let a := bget h 0;
  let s := bget h 8;
  if q == 1 then l6 (l13 h 0 0 c) d 0 0
  else if k == 2 then l6 (l13 h 0 0 c) d 2 a
  else if k == 32 then l13 h 0 0 c else if k == 33 then l13 h 0 0 c else if k == 34 then l13 h 0 0 c
  else if q == 2 then (if l29 h == 1 then bset (bset (l13 h 0 0 c) 8 (s - 1)) 2 3 else l13 h 0 0 c)
  else if k == 106 then bset (l13 h 0 0 c) 2 3 else if k == 38 then l13 h 1 1 c else l31 h c

-- the word from i to j; `Option` (its bytes packed): its argument stands on the same line
def l19 (x : List UInt8) (i j : UInt64) (h : Buf) : Buf :=
  let k := s3 x i j;
  let q := l18 x i j;
  let c := bget h 0 + (j - i);
  if k == 1 then l14 h c else if k == 93 then l14 h c else if k == 105 then l14 h c else if k == 107 then l14 h c else if k == 116 then l14 h c
  else if (if k == 14 then (if j - i == 6 then s82 x i j else 0) else 0) == 121424789663823 then bset (l31 h c) 2 4
  else if bget h 1 == 1 then (if k == 97 then l15 h c else if k == 92 then l15 h c else if k == 98 then l15 h c else l20 h k q c)
  else l20 h k q c

-- NL: does the token at the scan start the body of a `let` without `;`? a: 1 for if / let / match, 0 for a token that
-- can be an argument; q: l8's answer (the positions up to the innermost let of the depth, 0: none); 0: no, else q
def l21 (h : Buf) (a q : UInt64) : UInt64 :=
  let s := bget h 8;
  if bget h 1 == 1 then
    if bget h 2 == 1 then
      if q == 0 then 0
      else if a == 1 then q
      else if bget h (6 + 4 * s) == 0 then 0
      else if bget h (7 + 4 * s) < bget h 0 then 0 else q
    else 0
  else 0

-- NL for the word from i to j (headers, scope words, then / else / with never start a body)
def l22 (x : List UInt8) (i j : UInt64) (h : Buf) (q : UInt64) : UInt64 :=
  let k := s3 x i j;
  let w := l18 x i j;
  if k == 1 then 0 else if k == 93 then 0 else if k == 97 then 0 else if k == 92 then 0 else if k == 98 then 0
  else if w == 1 then l21 h 1 q else if k == 2 then l21 h 1 q else if k == 32 then l21 h 1 q
  else if k == 33 then 0 else if k == 34 then 0 else if w == 2 then 0 else l21 h 0 q

-- close the let (r - 1 positions stay) when r is not 0; the token then follows no argument-taking token
def l23 (h : Buf) (r : UInt64) : Buf := if r == 0 then h else bset (bset h 8 (r - 1)) 2 0

-- record the offset i when r is not 0
def l24 (o : Buf) (r i : UInt64) : Buf := if r == 0 then o else bpush o i

-- a `,`: in a list of fields the next one comes
def l32 (h : Buf) (q : UInt64) : Buf :=
  let c := bget h 0 + 1;
  if q == 0 then l16 h 0 c else bset (l16 h 3 c) 8 q

-- a bracket at i, c = its first byte: its length for one that opens, 4 more for one that closes, 0: none
def l26 (x : List UInt8) (i c : UInt64) : UInt64 :=
  if c == 40 then 1 else if c == 123 then 1 else if c == 41 then 5 else if c == 125 then 5
  else if c == 226 then
    (if rd x (i + 1) == 159 then (if rd x (i + 2) == 168 then 3 else if rd x (i + 2) == 169 then 7 else 0) else 0)
  else 0

-- the end of a text or a character constant, from after its opening quote q
def l33 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, q => i
  | n + 1, x, i, q => if i < len x then (if rd x i == 92 then l33 n x (i + 2) q else if rd x i == q then i + 1 else l33 n x (i + 1) q) else i

-- 1: a quote
def l34 (c : UInt64) : UInt64 := if c == 34 then 1 else if c == 39 then 1 else 0

-- the scan from byte i; o: the offsets of the NL body starts so far; the result: o, then the verdict
def l9 : Nat → List UInt8 → Buf → UInt64 → Buf → Buf
  | 0, x, o, i, h => bpush o (if i < len x then 0 else bget h 7)
  | n + 1, x, o, i, h =>
    if i < len x then
      let c := rd x i;
      let k := bget h 0;
      if c == 10 then l9 n x o (i + 1) (bset (bset (bset h 0 0) 1 1) 3 0)
      else if c == 32 then l9 n x o (i + 1) (bset (bset h 0 (k + 1)) 3 0)
      else if c == 13 then l9 n x o (i + 1) (bset (bset h 0 (k + 1)) 3 0)
      else if c == 45 then
        if rd x (i + 1) == 45 then l9 n x o (s12 (len' x) x (i + 2) 10) (bset h 3 0)
        else l9 n x o (i + 1) (l16 h 0 (k + 1))
      else if c == 47 then
        if rd x (i + 1) == 45 then
          if rd x (i + 2) == 45 then
            let (p, z) := l4 (len' x) x (i + 3) (k + 3) 0;
            let (c1, w1) := z;
            let (j, z2) := l3 (len' x) x p 0 c1 w1;
            let (c2, w2) := z2;
            l9 n x o j (l14 h c2)
          else if rd x (i + 2) == 33 then
            let (p, z) := l4 (len' x) x (i + 3) (k + 3) 0;
            let (c1, w1) := z;
            let (j, z2) := l3 (len' x) x p 0 c1 w1;
            let (c2, w2) := z2;
            let b := if w2 == 1 then 1 else bget h 1;
            l9 n x o j (bset (bset (bset h 0 c2) 1 b) 3 0)
          else
            let (j, z2) := l3 (len' x) x (i + 2) 0 (k + 2) 0;
            let (c2, w2) := z2;
            let b := if w2 == 1 then 1 else bget h 1;
            l9 n x o j (bset (bset (bset h 0 c2) 1 b) 3 0)
        else l9 n x o (i + 1) (l16 h 0 (k + 1))
      else if c == 124 then
        if rd x (i + 1) == 124 then
          (if rd x (i + 2) == 124 then l9 n x o (i + 3) (l16 h 0 (k + 3)) else l9 n x o (i + 2) (l16 h 0 (k + 2)))
        else if rd x (i + 1) == 62 then l9 n x o (i + 2) (l16 h 0 (k + 2))
        else l9 n x o (i + 1) (l17 h)
      else if c == 60 then
        if rd x (i + 1) == 60 then
          (if rd x (i + 2) == 60 then l9 n x o (i + 3) (l16 h 0 (k + 3)) else l9 n x o (i + 1) (l16 h 0 (k + 1)))
        else if rd x (i + 1) == 124 then l9 n x o (i + 2) (l16 h 0 (k + 2))
        else l9 n x o (i + 1) (l16 h 0 (k + 1))
      else if c == 64 then
        if rd x (i + 1) == 91 then
          let j := s12 (len' x) x (i + 2) 93;
          l9 n x o (j + 1) (l14 h (k + (j + 1 - i)))
        else l9 n x o (i + 1) (l16 h 0 (k + 1))
      else if l34 c == 1 then
        let j := l33 (len' x) x (i + 1) c;
        let r := l21 h 0 (l8 (len' x) h 2 (bget h 6) (bget h 8));
        l9 n x (l24 o r i) j (l13 (l23 h r) 1 1 (k + (j - i)))
      else if 0 < l26 x i c then
        let w := l26 x i c;
        let d := bget h 6;
        if w < 4 then
          let r := l21 h 0 (l8 (len' x) h 2 d (bget h 8));
          l9 n x (l24 o r i) (i + w) (bset (bset (l13 (l23 h r) 1 0 (k + 1)) 6 (d + 1)) 2 (if c == 123 then 3 else 0))
        else
          let e := if d == 0 then 0 else d - 1;
          l9 n x o (i + (w - 4)) (bset (l7 (len' x) (l13 h 0 1 (k + 1)) d) 6 e)
      else if c == 44 then l9 n x o (i + 1) (l32 h (l8 (len' x) h 3 (bget h 6) (bget h 8)))
      else if c == 91 then
        let r := l21 h 0 (l8 (len' x) h 2 (bget h 6) (bget h 8));
        l9 n x (l24 o r i) (i + 1) (l13 (l23 h r) 1 0 (k + 1))
      else if c == 93 then l9 n x o (i + 1) (l13 h 0 1 (k + 1))
      else if c == 59 then
        let d := bget h 6;
        let g := l13 h 0 0 (k + 1);
        let r := l8 (len' x) g 2 d (bget g 8);
        l9 n x o (i + 1) (if r == 0 then bset g 7 0 else bset g 8 (r - 1))
      else if c == 61 then
        (if rd x (i + 1) == 62 then l9 n x o (i + 2) (l16 h 2 (k + 2)) else l9 n x o (i + 1) (l16 h 0 (k + 1)))
      else if c == 46 then
        let r := l21 h 0 (l8 (len' x) h 2 (bget h 6) (bget h 8));
        let b := if i == 0 then k0 else if rd x (i - 1) == 32 then 1 else 0;
        let p := if i == 0 then k0 else s0 (rd x (i - 1));
        l9 n x o (i + 1) (l25 h (l37 (rd x (i + 1)) (rd x (i + 2))) b r p)
      else if s0 c == 1 then
        let j := s1 (len' x) x i;
        let r := l22 x i j h (l8 (len' x) h 2 (bget h 6) (bget h 8));
        l9 n x (l24 o r i) j (l19 x i j (l23 h r))
      else l9 n x o (i + 1) (l16 h 0 (k + l2 c))
    else bpush o (bget h 7)

-- the whole scan: the offsets of the NL body starts, then the verdict
def l28 (x : List UInt8) : Buf :=
  l9 (len' x) x bnew 0 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 0) 1) 0) 0) 0) 0) 0) 1) 0)

-- 1: a line feed follows every carriage return from i on.  In a comment Lean takes a lone one as any other byte, but many editors begin a new line there: the reader would see
-- code where the compiler sees a comment
def l40 : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 1
  | n + 1, x, i =>
    if i < len x then
      if rd x i == 13 then (if rd x (i + 1) == 10 then l40 n x (i + 1) else 0) else l40 n x (i + 1)
    else 1

-- the layout check: 1 accepted, 0 rejected
def l10 (x : List UInt8) : UInt64 :=
  if l40 (len' x) x 0 == 1 then
    let o := l28 x;
    bget o (bsize o - 1)
  else 0

-- 1: the token words from i have as many `;` (b) as `let` (a); m: inside an identifier
def l27 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, m, a, b => 0
  | n + 1, t, i, m, a, b =>
    if i < bsize t then
      let k := bget t i;
      if m == 1 then (if k == 0 then l27 n t (i + 1) 0 a b else l27 n t (i + 2) 1 a b)
      else if k == 5 then l27 n t (i + 9) 0 a b
      else if k == 14 then l27 n t (i + 1) 1 a b
      else if k == 88 then l27 n t (i + 1) 1 a b
      else if k == 2 then l27 n t (i + 1) 0 (a + 1) b
      else if k == 13 then l27 n t (i + 1) 0 a (b + 1)
      else l27 n t (i + 1) 0 a b
    else if a == b then 1 else 0

-- the lexer: the raw lexer s43 when every let has its `;`; else the lexer loop with the NL body starts of the layout
-- scan (a `;` token before the token at each)
def s10 (x : List UInt8) : Buf :=
  let t := s43 x;
  if l27 16777216 t 0 0 0 0 == 1 then t else s9 16777216 x 0 bnew (l28 x) 0

end C
