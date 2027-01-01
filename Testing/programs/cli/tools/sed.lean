-- sed [-nEr] SCRIPT [FILE ..], or -e SCRIPT once or more instead of SCRIPT. A script is commands with `;`, blanks or newlines between them: [ADDRESS[,ADDRESS]][!]COMMAND. ADDRESS: a line number, $, /PATTERN/ or \cPATTERNc. COMMAND: `{` commands `}`, d p q = h H g G x P, l, n N D, : b t, y/a/b/, a, i and c (`i\`, newline, text; a backslash before a character of the text is dropped, and before a newline the text goes on) and s/PATTERN/NEW/ with the flags g, p, i and a number. An empty PATTERN is the last one used. `#` starts a comment; a first line `#n` is -n.
-- lib: Text Args AllOpts Print Say Lit Class Files Pat First Groups Read
-- stdin: no
-- args: count
-- files: after e nErsf:e:
-- status: last
def flag (x : List UInt8) (c : UInt64) (b : Buf) : UInt64 := flagIn (len' x) c 0 b
-- the script, read into a table and the patterns
def blanks : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 32 || rd x i == 9 then blanks n x (i + 1) else i
-- 1 if c can stand around a pattern: any byte but a newline or a backslash
def fence (c : UInt64) : UInt64 := if c == 0 || c == 10 || c == 92 then 0 else 1
-- 1 if a backslash before c changes what c means in a pattern: ( ) { } | + ? < > . * [ ] ^ $ ' and the other quote
def magic (c : UInt64) : UInt64 := if 40 ≤ c && c ≤ 43 || 123 ≤ c && c ≤ 125 || c == 63 || c == 60 || c == 62 || c == 46 || c == 91 || c == 93 || c == 94 || c == 36 || c == 39 || c == 96 then 1 else 0
-- where the next z is that ends a pattern, 0 if there is none. s: 0 outside of [ ], 1 at its start, 2 in it, else in [. .], [= =] or [: :] with this sign
def patEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, z, s, i => 0
  | n + 1, x, z, s, i =>
    let c : UInt64 := rd x i
    if c == 0 || c == 10 then 0 else
    let d : UInt64 := rd x (i + 1)
    if s == 0 then
      if c == z then i else
      if c == 92 then (if d == 0 || d == z && (magic z == 1 || wordByte z == 1) then 0 else patEnd n x z 0 (i + 2)) else
      if c == 91 then (if d == 94 then patEnd n x z 1 (i + 2) else patEnd n x z 1 (i + 1)) else patEnd n x z 0 (i + 1)
    else if 2 < s then (if c == s && d == 93 then patEnd n x z 2 (i + 2) else patEnd n x z s (i + 1))
    else if c == 93 && s == 2 then patEnd n x z 0 (i + 1)
    else if c == 91 && (d == 46 || d == 58 || d == 61) then patEnd n x z d (i + 2)
    else patEnd n x z 2 (i + 1)
-- the pattern from i up to the next z. In the result i is behind the z, 0 if something is wrong; the pattern ends where the buffer does
def pattern (x : List UInt8) (k z i : UInt64) (b : Buf) (f : UInt64) : Cur :=
  let e : UInt64 := patEnd (len' x) x z 0 i
  if e == 0 || e == i then { b := b, i := 0 } else
  let h : UInt64 := bsize b
  let r := reads (len' x) x k 1 f 65536 0 2 (h + 1) (h + 2) i e (bpush (bpush (bpush b 7) 6) 6)
  let j := r.i
  { b := r.b, i := if j == 0 then 0 else e + 1 }
-- an address. t: 0 none, 1 the line a, 2 the last line, 3 the lines with the pattern that ends before a; i is behind it, 0 if it is wrong
structure Place where
  b : Buf
  t : UInt64
  a : UInt64
  i : UInt64
def place (x : List UInt8) (k i : UInt64) (b : Buf) : Place :=
  let c : UInt64 := rd x i
  if c == 36 then { b := b, t := 2, a := 0, i := i + 1 } else
  if 48 ≤ c && c ≤ 57 then
    let p := digits1 (len' x) x i (argEnd (len' x) x i) 0
    { b := b, t := 1, a := p.c, i := if p.c == 0 then 0 else p.to } else
  let z : UInt64 := if c == 92 then rd x (i + 1) else c
  if c == 47 || c == 92 then
    if fence z == 0 then { b := b, t := 0, a := 0, i := 0 } else
    let st : UInt64 := if c == 92 then i + 2 else i + 1
    if rd x st == z then { b := b, t := 3, a := 4611686018427387904, i := st + 1 } else
    let r := pattern x k z (if c == 92 then i + 2 else i + 1) b 0
    let j := r.i
    let h := bsize r.b
    { b := r.b, t := 3, a := h, i := j }
  else { b := b, t := 0, a := 0, i := i }
-- the address behind the comma at i, or none if there is no comma
def second (x : List UInt8) (k p i : UInt64) (b : Buf) : Place :=
  if p == 0 || rd x i != 44 then { b := b, t := 0, a := 0, i := i } else
  let r := place x k (blanks (len' x) x (i + 1)) b
  let t := r.t
  let a := r.a
  let j := r.i
  { b := r.b, t := t, a := a, i := if t == 0 then 0 else j }
-- what \c stands for in the new text, 256 if it is refused. Not for a group, \1 to \9
def plainOf (c : UInt64) : UInt64 := if letter c != 0 then letter c else if c == 0 || wordByte c == 1 then 256 else c
def groupSign (c : UInt64) : UInt64 := if 49 ≤ c && c ≤ 57 then 1 else 0
-- the z that ends the new text, 0 if there is none or if something is wrong
def newEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, z, i => 0
  | n + 1, x, z, i =>
    let c : UInt64 := rd x i
    if c == 0 || c == 10 then 0 else if c == z then i else
    if c == 92 then (if groupSign (rd x (i + 1)) == 0 && plainOf (rd x (i + 1)) == 256 || rd x (i + 1) == z && wordByte z == 1 then 0 else newEnd n x z (i + 2)) else newEnd n x z (i + 1)
-- 1 if the pattern that ends before h has all groups that the new text i .. e - 1 speaks of
def groupsThere : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, h, i, e, b => 0
  | n + 1, x, h, i, e, b =>
    if i < e then
      if rd x i == 92 then (if groupSign (rd x (i + 1)) == 1 && markOf 10 b h (rd x (i + 1) - 48) 1099511627776 == 0 then 0 else groupsThere n x h (i + 2) e b)
      else groupsThere n x h (i + 1) e b
    else 1
-- the flags of s: which match is the first to be replaced (0: nothing said), g, p; i is behind them, 0 if one comes twice
structure Flags where
  k : UInt64
  g : UInt64
  p : UInt64
  u : UInt64
  i : UInt64
def flags : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Flags
  | 0, x, k, g, p, u, i => { k := k, g := g, p := p, u := u, i := 0 }
  | n + 1, x, k, g, p, u, i =>
    let c : UInt64 := rd x i
    if c == 103 then (if g == 1 then { k := k, g := g, p := p, u := u, i := 0 } else flags n x k 1 p u (i + 1)) else
    if c == 112 then (if p == 1 then { k := k, g := g, p := p, u := u, i := 0 } else flags n x k g 1 u (i + 1)) else
    if c == 105 then (if u == 1 then { k := k, g := g, p := p, u := u, i := 0 } else flags n x k g p 1 (i + 1)) else
    if 48 ≤ c && c ≤ 57 then
      let q := digits1 (len' x) x i (argEnd (len' x) x i) 0
      if k != 0 || q.c == 0 then { k := k, g := g, p := p, u := u, i := 0 } else flags n x q.c g p u q.to
    else { k := k, g := g, p := p, u := u, i := i }
-- one command is 12 numbers in the table t: two addresses (t, a), 1 for `!`, its letter, and for s: its pattern ends before the 6th, the new text is 7th .. 8th - 1, the flags k g p. The first number also says how a range stands: 4 more in it, 8 more behind it
structure Table where
  b : Buf
  t : Buf
  i : UInt64
def row (t : Buf) (p a q c g l : UInt64) : Buf := bpush (bpush (bpush (bpush (bpush (bpush t p) a) q) c) g) l
def subst (x : List UInt8) (k i p a q c g : UInt64) (b t : Buf) : Table :=
  let z : UInt64 := rd x i
  if fence z == 0 then { b := b, t := t, i := 0 } else
  let m : UInt64 := patEnd (len' x) x z 0 (i + 1)
  if m == 0 then { b := b, t := t, i := 0 } else
  let e : UInt64 := newEnd (len' x) x z (m + 1)
  if e == 0 then { b := b, t := t, i := 0 } else
  let f := flags (len' x) x 0 0 0 0 (e + 1)
  if m == i + 1 then (if f.u == 1 then { b := b, t := t, i := 0 } else { b := b, t := row (row t p a q c g 115) 4611686018427387904 (m + 1) e f.k f.g f.p, i := f.i }) else
  let r := pattern x k z (i + 1) b f.u
  let j := r.i
  let h := bsize r.b
  if j == 0 then { b := r.b, t := t, i := 0 } else
  if 65536 < h || groupsThere (len' x) x h j e r.b == 0 then { b := r.b, t := t, i := 0 } else
  { b := r.b, t := row (row t p a q c g 115) h j e f.k f.g f.p, i := f.i }
-- the command at i; behind it only blanks may stand before a `;`, a newline or the end
def ended (x : List UInt8) (i : UInt64) : UInt64 :=
  if i == 0 then 0 else
  let j : UInt64 := blanks (len' x) x i
  if rd x j == 0 || rd x j == 10 || rd x j == 59 || rd x j == 35 || rd x j == 125 then j else 0
-- 1 for the letters of the commands that take nothing: d p = h H g G x, and q without a range
def bare (l q : UInt64) : UInt64 := if l == 110 || l == 78 || l == 68 || l == 108 || l == 80 || l == 100 || l == 112 || l == 61 || l == 104 || l == 72 || l == 103 || l == 71 || l == 120 || l == 113 && q == 0 then 1 else 0
-- behind a backslash in a string of y: the character meant, 256 if refused
def yEsc (d z : UInt64) : UInt64 := if d == z then z else if d == 110 then 10 else if d == 92 then 92 else 256
-- where the z is that ends a string of y, 0 if there is none or something is wrong
def yEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, z, i => 0
  | n + 1, x, z, i =>
    let c : UInt64 := rd x i
    if c == z then i else if c == 0 || c == 10 then 0 else
    if c == 92 then (if yEsc (rd x (i + 1)) z == 256 then 0 else yEnd n x z (i + 2)) else yEnd n x z (i + 1)
-- the character of the string at i, and where the next one is
def yChar (x : List UInt8) (z i : UInt64) : UInt64 := if rd x i == 92 then yEsc (rd x (i + 1)) z else rd x i
def yNext (x : List UInt8) (i : UInt64) : UInt64 := if rd x i == 92 then i + 2 else i + 1
def yCount : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => k
  | n + 1, x, i, e, k => if i < e then yCount n x (yNext x i) e (k + 1) else k
-- the byte c after y: the strings are at i .. e - 1 and from k on
def yMap : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, z, i, e, k, c, r => r
  | n + 1, x, z, i, e, k, c, r => if i < e then (if yChar x z i == c then yChar x z k else yMap n x z (yNext x i) e (yNext x k) c r) else r
-- y on the line 0 .. len - 1 of s, from p on
def yLine : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → UInt64 → Buf
  | 0, x, z, i, e, k, s, p, last => s
  | n + 1, x, z, i, e, k, s, p, last =>
    if p < last then
      let c : UInt64 := bget s p
      let d : UInt64 := yMap (len' x) x z i e k c c
      yLine n x z i e k (bset s p d) (p + 1) last
    else s
-- 1 if c can stand in a label: a letter, a digit, . _ or -
def labelByte (c : UInt64) : UInt64 := if 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || 48 ≤ c && c ≤ 57 || c == 46 || c == 95 || c == 45 then 1 else 0
def labelEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if labelByte (rd x i) == 1 then labelEnd n x (i + 1) else i
-- 1 if the texts i .. e - 1 and j .. f - 1 are the same
def sameText : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, f => 0
  | n + 1, x, i, e, j, f =>
    if i < e then (if j < f && rd x i == rd x j then sameText n x (i + 1) e (j + 1) f else 0) else if j < f then 0 else 1
-- the row of the first `:` from the row r on whose label is i .. e - 1, the end of the table if there is none
def findLabel : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, r, i, e => bsize t
  | n + 1, x, t, r, i, e =>
    if r < bsize t then
      if bget t (r + 5) == 58 && sameText (len' x) x (bget t (r + 6)) (bget t (r + 7)) i e == 1 then r else findLabel n x t (r + 12) i e
    else bsize t
-- 1 if from the row r on no label stands a second time and every label that b or t names is there
def labelsThere : Nat → List UInt8 → Buf → UInt64 → UInt64
  | 0, x, t, r => 0
  | n + 1, x, t, r =>
    if r < bsize t then
      let c : UInt64 := bget t (r + 5)
      let i : UInt64 := bget t (r + 6)
      let e : UInt64 := bget t (r + 7)
      if c == 58 && findLabel 1152921504606846976 x t 0 i e != r then 0 else
      if (c == 98 || c == 116) && i < e && findLabel 1152921504606846976 x t 0 i e == bsize t then 0 else labelsThere n x t (r + 12)
    else 1
-- the end of the line at i
def toEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 || rd x i == 10 then i else toEnd n x (i + 1)
-- where the text of i or c that starts at i ends: at the first newline without a backslash before it, or at the end; 0: a backslash ends the script
def textEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i =>
    if rd x i == 0 || rd x i == 10 then i else
    if rd x i == 92 then (if rd x (i + 1) == 0 then 0 else textEnd n x (i + 2)) else textEnd n x (i + 1)
-- append the text i .. e - 1 of the script without its backslashes
def textOut : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o =>
    if i < e then (if rd x i == 92 then textOut n x (i + 2) e (put o (rd x (i + 1))) else textOut n x (i + 1) e (put o (rd x i))) else o
-- where the first newline of the line 0 .. e - 1 of s is, e if there is none
def upToNl : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64
  | 0, x, s, p, e => p
  | n + 1, x, s, p, e => if p < e then (if bget s p == 10 then p else upToNl n x s (p + 1) e) else e
def command (x : List UInt8) (k i : UInt64) (b t : Buf) : Table :=
  let r := place x k i b
  let p := r.t
  let a := r.a
  let i1 := r.i
  if i1 == 0 then { b := r.b, t := t, i := 0 } else
  let r := second x k p (blanks (len' x) x i1) r.b
  let q := r.t
  let c := r.a
  let i2 := r.i
  if i2 == 0 then { b := r.b, t := t, i := 0 } else
  let j : UInt64 := blanks (len' x) x i2
  let g : UInt64 := if rd x j == 33 then 1 else 0
  let j : UInt64 := if g == 1 then blanks (len' x) x (j + 1) else j
  let l : UInt64 := rd x j
  if l == 115 then
    let y := subst x k (j + 1) p a q c g r.b t
    let i3 := y.i
    { b := y.b, t := y.t, i := ended x i3 }
  else if l == 58 || l == 98 || l == 116 then
    if l == 58 && (p != 0 || g != 0) then { b := r.b, t := t, i := 0 } else
    let s : UInt64 := blanks (len' x) x (j + 1)
    let e : UInt64 := labelEnd (len' x) x s
    if l == 58 && e == s then { b := r.b, t := t, i := 0 } else
    { b := r.b, t := row (row t p a q c g l) s e 0 0 0 0, i := ended x e }
  else if l == 121 then
    let z : UInt64 := rd x (j + 1)
    if fence z == 0 then { b := r.b, t := t, i := 0 } else
    let e1 : UInt64 := yEnd (len' x) x z (j + 2)
    if e1 == 0 then { b := r.b, t := t, i := 0 } else
    let e2 : UInt64 := yEnd (len' x) x z (e1 + 1)
    if e2 == 0 then { b := r.b, t := t, i := 0 } else
    if yCount (len' x) x (j + 2) e1 0 != yCount (len' x) x (e1 + 1) e2 0 then { b := r.b, t := t, i := 0 } else
    { b := r.b, t := row (row t p a q c g l) (j + 2) e1 z 0 0 0, i := ended x (e2 + 1) }
  else if l == 123 then { b := r.b, t := row (row t p a q c g l) 0 0 0 0 0 0, i := j + 1 }
  else if bare l q == 1 then { b := r.b, t := row (row t p a q c g l) 0 0 0 0 0 0, i := ended x (j + 1) }
  else if l == 105 || l == 99 || l == 97 then
    if rd x (j + 1) != 92 || rd x (j + 2) != 10 then { b := r.b, t := t, i := 0 } else
    let e : UInt64 := textEnd (len' x) x (j + 3)
    { b := r.b, t := row (row t p a q c g l) (j + 3) e 0 0 0 0, i := e }
  else { b := r.b, t := t, i := 0 }
-- all commands from i up to the end of the argument; i is 0 if one is wrong
def script : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → Table
  | 0, x, k, d, i, b, t => { b := b, t := t, i := 0 }
  | n + 1, x, k, d, i, b, t =>
    let c : UInt64 := rd x i
    if c == 0 then { b := b, t := t, i := if d == 0 then i else 0 } else
    if c == 32 || c == 9 || c == 10 || c == 59 then script n x k d (i + 1) b t else
    if c == 35 then script n x k d (toEnd (len' x) x i) b t else
    if c == 125 then { b := b, t := t, i := if d == 0 then 0 else ended x (i + 1) } else
    let h : UInt64 := bsize t
    let r := command x k i b t
    let j := r.i
    if j == 0 then { b := r.b, t := r.t, i := 0 } else
    if bget r.t (h + 5) == 123 then
      let y := script n x k (d + 1) j r.b r.t
      let j2 := y.i
      if j2 == 0 then { b := y.b, t := y.t, i := 0 } else
      let f : UInt64 := bsize y.t - h - 12
      script n x k d j2 y.b (bset y.t (h + 6) f)
    else script n x k d j r.b r.t
-- the scripts behind the options -e
def scripts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf → Buf → Table
  | 0, x, k, j, a, b, t => { b := b, t := t, i := 0 }
  | n + 1, x, k, j, a, b, t =>
    if j < bsize a then
      if bget a j == 101 then
        let r := script (len' x) x k 0 (bget a (j + 1)) b t
        let i := r.i
        if i == 0 then { b := r.b, t := r.t, i := 0 } else scripts n x k (j + 2) a r.b r.t
      else scripts n x k (j + 2) a b t
    else { b := b, t := t, i := 1 }
-- the line under work is the first e numbers of a buffer. Write c at the place w, which is in the buffer or just behind it
def write (r : Buf) (w c : UInt64) : Buf := if w < bsize r then bset r w c else bpush r c
def load : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, j, w, s => s
  | n + 1, x, i, j, w, s => if i < j then load n x (i + 1) j (w + 1) (write s w (rd x i)) else s
def carry : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, s, p, q, w, r => r
  | n + 1, s, p, q, w, r => if p < q then carry n s (p + 1) q (w + 1) (write r w (bget s p)) else r
def shown : Nat → List UInt8 → Buf → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, p, e, o => o
  | n + 1, x, s, p, e, o => if p < e then shown n x s (p + 1) e (put o (bget s p)) else o
-- s on the line 0 .. e - 1 of s, from a on: u is 1 if a match ended at a, k: so many matches are left as they are, y: 1 if one was replaced. The result is 0 .. e - 1 of r; e is 2^38 or more if it is too long
structure Done where
  b : Buf
  r : Buf
  e : UInt64
  y : UInt64
-- the new text i .. j - 1 for the match p .. q - 1 of the line 0 .. e - 1 of s, written to w; it stops when w is 2^38. The pattern ends before z, its second copy is h numbers further on
def putNew : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Done
  | 0, x, z, h, e, i, j, p, q, w, b, s, r => { b := b, r := r, e := w, y := 1 }
  | n + 1, x, z, h, e, i, j, p, q, w, b, s, r =>
    if i < j && w < 274877906944 then
      let c : UInt64 := rd x i
      if c == 38 then putNew n x z h e (i + 1) j p q (w + (q - p)) b s (carry 1099511627776 s p q w r) else
      if c == 92 then
        if groupSign (rd x (i + 1)) == 1 then
          let g := group s e h z (rd x (i + 1) - 48) p q b
          let p1 := g.p
          let q1 := g.q
          putNew n x z h e (i + 2) j p q (w + (q1 - p1)) g.b s (carry 1099511627776 s p1 q1 w r)
        else putNew n x z h e (i + 2) j p q (w + 1) b s (write r w (plainOf (rd x (i + 1))))
      else putNew n x z h e (i + 1) j p q (w + 1) b s (write r w c)
    else { b := b, r := r, e := w, y := 1 }
def change : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Done
  | 0, x, z, i, j, g, e, a, u, k, y, w, b, s, r => { b := b, r := r, e := w, y := y }
  | n + 1, x, z, i, j, g, e, a, u, k, y, w, b, s, r =>
    let m := first s z 0 a e b
    let mk := m.k
    let q := m.t
    let p : UInt64 := e + 1 - mk
    if mk == 0 then { b := m.b, r := carry 1099511627776 s a e w r, e := w + (e - a), y := y } else
    if u == 1 && p == a && q == a then
      (if a < e then change n x z i j g e (a + 1) 0 k y (w + 1) m.b s (write r w (bget s a)) else { b := m.b, r := r, e := w, y := y }) else
    if 1 < k then change n x z i j g e q 1 (k - 1) y (w + (q - a)) m.b s (carry 1099511627776 s a q w r) else
    let h : UInt64 := bsize m.b / 2
    let f := putNew (len' x) x z h e i j p q (w + (p - a)) m.b s (carry 1099511627776 s a p w r)
    let l := f.e
    if !(l < 274877906944) then { b := f.b, r := f.r, e := l, y := 1 } else
    if g == 1 then change n x z i j g e q 1 k 1 l f.b s f.r else { b := f.b, r := carry 1099511627776 s q e l f.r, e := l + (e - q), y := 1 }
-- does the address (t, a) mean this line, the number h? last: 1 if it is the last one
structure Tried where
  b : Buf
  ok : UInt64
  lp : UInt64
def meant (t a h last e : UInt64) (s b : Buf) (lp : UInt64) : Tried :=
  if t == 1 then { b := b, ok := if h == a then 1 else 0, lp := lp } else
  if t == 2 then { b := b, ok := last, lp := lp } else
  -- a is 2^62 for the empty expression: the last one used; there is none if lp is 2^62, and then lp becomes 2^62 + 1
  let z : UInt64 := if a == 4611686018427387904 then lp else a
  if z == 4611686018427387904 then { b := b, ok := 0, lp := 4611686018427387905 } else
  let r := first s z 0 0 e b
  let k := r.k
  { b := r.b, ok := if k == 0 then 0 else 1, lp := z }
-- is the command at j of the table for this line?
structure Turn where
  b : Buf
  t : Buf
  ok : UInt64
  lp : UInt64
def chosen (j h last e : UInt64) (s b t : Buf) (lp : UInt64) : Turn :=
  let p : UInt64 := bget t j
  let a : UInt64 := bget t (j + 1)
  let q : UInt64 := bget t (j + 2)
  let c : UInt64 := bget t (j + 3)
  if p == 0 then { b := b, t := t, ok := 1, lp := lp } else
  if q == 0 then (let r := meant p a h last e s b lp; let k := r.ok; let m := r.lp; { b := r.b, t := t, ok := k, lp := m }) else
  if 7 < p then { b := b, t := t, ok := 0, lp := lp } else
  if 3 < p then
    let over : UInt64 := if p == 5 then 9 else p - 4
    if q == 1 then { b := b, t := if h < c then t else bset t j over, ok := if h ≤ c then 1 else 0, lp := lp } else
    let r := meant q c h last e s b lp
    let k := r.ok
    let m := r.lp
    { b := r.b, t := if k == 1 then bset t j over else t, ok := 1, lp := m } else
  if p == 1 then
    if h < a || q == 1 && h != a && c < h then { b := b, t := t, ok := 0, lp := lp } else { b := b, t := bset t j (if q == 1 && c ≤ h then 9 else 5), ok := 1, lp := lp } else
  let r := meant p a h last e s b lp
  let k := r.ok
  let m := r.lp
  { b := r.b, t := if k == 1 && !(q == 1 && c ≤ h) then bset t j (p + 4) else t, ok := k, lp := m }
-- print the line; w is 1 if a newline is owed: the last line has none at its end (l is 0), and one is needed only if something follows
def line (x : List UInt8) (s : Buf) (e l w : UInt64) (o : List UInt8) : List UInt8 :=
  let o := shown 1099511627776 x s 0 e (if w == 1 then put o 10 else o)
  if l == 1 then put o 10 else o
-- all commands from j on for one line. c: 0 the end was reached, 1 d, 2 q, 3 the line got too long
-- append the text i .. e - 1 of the script without its backslashes to the first w numbers of b
structure Wrote where
  b : Buf
  w : UInt64
def textIn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Wrote
  | 0, x, i, e, w, b => { b := b, w := w }
  | n + 1, x, i, e, w, b =>
    if i < e then
      if rd x i == 92 then textIn n x (i + 2) e (w + 1) (write b w (rd x (i + 1))) else textIn n x (i + 1) e (w + 1) (write b w (rd x i))
    else { b := b, w := w }
-- the line p .. e - 1 of s as the command l writes it, from the column col on: escapes, at most 69 characters and a backslash on a line, a `$` at the end
def listed : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, p, e, col, o => o
  | n + 1, x, s, p, e, col, o =>
    if p < e then
      let c : UInt64 := bget s p
      let l : UInt64 := if c == 92 then 92 else if c == 7 then 97 else if c == 8 then 98 else if c == 12 then 102 else if c == 10 then 110 else if c == 13 then 114 else if c == 9 then 116 else if c == 11 then 118 else 0
      let w : UInt64 := if l != 0 then 2 else if 32 ≤ c && c ≤ 126 then 1 else 4
      let o := if 69 < col + w then put (put o 92) 10 else o
      let col : UInt64 := if 69 < col + w then w else col + w
      let o := if l != 0 then put (put o 92) l else if w == 1 then put o c else put (put (put (put o 92) (48 + c / 64)) (48 + c / 8 % 8)) (48 + c % 8)
      listed n x s (p + 1) e col o
    else put (put o 36) 10
structure State where
  b : Buf
  t : Buf
  s : Buf
  r : Buf
  k : Buf
  e : UInt64
  he : UInt64
  w : UInt64
  c : UInt64
  o : List UInt8
  aq : Buf
  an : UInt64
  jr : UInt64
  sf : UInt64
  lp : UInt64
def commands : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Buf → Buf → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → State
  | 0, x, j, h, last, l, e, he, w, b, t, s, r, hb, o, aq, an, sf, lp => { b := b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 0, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := lp }
  | n + 1, x, j, h, last, l, e, he, w, b, t, s, r, hb, o, aq, an, sf, lp =>
    if j < bsize t then
      let y := chosen j h last e s b t lp
      let pl : UInt64 := y.lp
      let k := y.ok
      let t := y.t
      if pl == 4611686018427387905 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 8, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      let c : UInt64 := bget t (j + 5)
      if k == bget t (j + 4) then (let z : UInt64 := if c == 123 then bget t (j + 6) else 0; commands n x (j + 12 + z) h last l e he w y.b t s r hb o aq an sf pl) else
      if c == 123 then commands n x (j + 12) h last l e he w y.b t s r hb o aq an sf pl else
      if c == 100 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 1, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      if c == 113 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 2, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      if c == 112 then commands n x (j + 12) h last l e he (1 - l) y.b t s r hb (line x s e l w o) aq an sf pl else
      if c == 61 then commands n x (j + 12) h last l e he 0 y.b t s r hb (put (dec 20 x h (if w == 1 then put o 10 else o)) 10) aq an sf pl else
      if c == 104 then commands n x (j + 12) h last l e e w y.b t s r (carry 1099511627776 s 0 e 0 hb) o aq an sf pl else
      if c == 103 then commands n x (j + 12) h last l he he w y.b t (carry 1099511627776 hb 0 he 0 s) r hb o aq an sf pl else
      if c == 120 then commands n x (j + 12) h last l he e w y.b t hb r s o aq an sf pl else
      if c == 72 then
        let f : UInt64 := he + 1 + e
        if !(f < 274877906944) then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 3, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
        commands n x (j + 12) h last l e f w y.b t s r (carry 1099511627776 s 0 e (he + 1) (write hb he 10)) o aq an sf pl else
      if c == 71 then
        let f : UInt64 := e + 1 + he
        if !(f < 274877906944) then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 3, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
        commands n x (j + 12) h last l f he w y.b t (carry 1099511627776 hb 0 he (e + 1) (write s e 10)) r hb o aq an sf pl else
      if c == 80 then
        let u : UInt64 := upToNl 1099511627776 x s 0 e
        let nl : UInt64 := if u < e then 1 else l
        commands n x (j + 12) h last l e he (1 - nl) y.b t s r hb (line x s u nl w o) aq an sf pl else
      if c == 97 then
        let tx := textIn (len' x) x (bget t (j + 6)) (bget t (j + 7)) an aq
        let v : UInt64 := tx.w
        if !(v + 1 < 274877906944) then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 3, o := o, aq := tx.b, an := an, jr := 0, sf := sf, lp := pl } else
        commands n x (j + 12) h last l e he w y.b t s r hb o (write tx.b v 10) (v + 1) sf pl else
      if c == 105 then
        commands n x (j + 12) h last l e he 0 y.b t s r hb (put (textOut (len' x) x (bget t (j + 6)) (bget t (j + 7)) (if w == 1 then put o 10 else o)) 10) aq an sf pl else
      if c == 99 then
        let q : UInt64 := bget t (j + 2)
        let p : UInt64 := bget t j
        let g : UInt64 := bget t (j + 4)
        if q != 0 && g == 0 && 3 < p && p < 8 && !(q == 2 && last == 1) then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 1, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
        { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := 0, c := 1, o := put (textOut (len' x) x (bget t (j + 6)) (bget t (j + 7)) (if w == 1 then put o 10 else o)) 10, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      if c == 108 then
        commands n x (j + 12) h last l e he 0 y.b t s r hb (listed 1099511627776 x s 0 e 0 (if w == 1 then put o 10 else o)) aq an sf pl else
      if c == 110 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 4, o := o, aq := aq, an := an, jr := j + 12, sf := sf, lp := pl } else
      if c == 78 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 5, o := o, aq := aq, an := an, jr := j + 12, sf := sf, lp := pl } else
      if c == 68 then
        let u : UInt64 := upToNl 1099511627776 x s 0 e
        if !(u < e) then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 1, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
        let f : UInt64 := e - (u + 1)
        let v := carry 1099511627776 s (u + 1) e 0 r
        { b := y.b, t := t, s := v, r := s, k := hb, e := f, he := he, w := w, c := 6, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      if c == 121 then
        let s2 := yLine 1099511627776 x (bget t (j + 8)) (bget t (j + 6)) (bget t (j + 7)) (bget t (j + 7) + 1) s 0 e
        commands n x (j + 12) h last l e he w y.b t s2 r hb o aq an sf pl else
      if c == 58 then commands n x (j + 12) h last l e he w y.b t s r hb o aq an sf pl else
      if c == 98 || c == 116 && sf == 1 then
        let to : UInt64 := findLabel 1152921504606846976 x t 0 (bget t (j + 6)) (bget t (j + 7))
        let to2 : UInt64 := if bget t (j + 6) < bget t (j + 7) then to else bsize t
        let sf2 : UInt64 := if c == 116 then 0 else sf
        { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 7, o := o, aq := aq, an := an, jr := to2, sf := sf2, lp := pl } else
      if c == 116 then commands n x (j + 12) h last l e he w y.b t s r hb o aq an sf pl else
      let z : UInt64 := bget t (j + 6)
      let zz : UInt64 := if z == 4611686018427387904 then pl else z
      if zz == 4611686018427387904 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 8, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      if z == 4611686018427387904 && groupsThere (len' x) x zz (bget t (j + 7)) (bget t (j + 8)) y.b == 0 then { b := y.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 8, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      let d := change 1099511627776 x zz (bget t (j + 7)) (bget t (j + 8)) (bget t (j + 10)) e 0 0 (bget t (j + 9)) 0 0 y.b s r
      let f := d.e
      let u := d.y
      let r := d.r
      if !(f < 274877906944) then { b := d.b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 3, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := pl } else
      let sf2 : UInt64 := if u == 1 then 1 else sf
      if u == 1 && bget t (j + 11) == 1 then commands n x (j + 12) h last l f he (1 - l) d.b t r s hb (line x r f l w o) aq an sf2 zz else commands n x (j + 12) h last l f he w d.b t r s hb o aq an sf2 zz
    else { b := b, t := t, s := s, r := r, k := hb, e := e, he := he, w := w, c := 0, o := o, aq := aq, an := an, jr := 0, sf := sf, lp := lp }
-- where the next file is that has something in it, from i on
def nextFile : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if i < len x && size x i == 0 then nextFile n x (i + 4) else i
-- the lines from i on in the file that ends at e; f: the file after it; h: the number of the line; q: 1 for -n; w: a newline is owed.
-- The commands start at the row rj. md: 0 the next line is read, 1 it is read and added to the line of length ps (N), 2 nothing is read (D: lt and lf are
-- the last and newline marks of the line); dc: how often D may still start again
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Buf → Buf → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8
  | 0, x, q, i, e, f, h, he, w, b, t, s, r, hb, o, aq, an, rj, md, ps, lt, lf, dc, sf, lp => put o 0
  | n + 1, x, q, i, e, f, h, he, w, b, t, s, r, hb, o, aq, an, rj, md, ps, lt, lf, dc, sf, lp =>
    if md == 2 || i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let i1 : UInt64 := if md == 2 then i else nextLine j e
      let last : UInt64 := if md == 2 then lt else if i1 == e && !(f < len x) then 1 else 0
      let l : UInt64 := if md == 2 then lf else if last == 1 && j == e then 0 else 1
      let w0 : UInt64 := if md == 1 then ps + 1 else 0
      let le : UInt64 := if md == 2 then ps else w0 + (j - i)
      if !(le < 274877906944) then put o 4 else
      let s0 := if md == 1 then write s ps 10 else s
      let s2 := if md == 2 then s0 else load (len' x) x i j w0 s0
      let y := commands 1125899906842624 x rj h last l le he w b t s2 r hb o aq an sf lp
      let c := y.c
      let w1 := y.w
      let e1 := y.e
      let s1 := y.s
      let he1 := y.he
      if c == 3 then put y.o 4 else
      if c == 8 then put y.o 1 else
      let more : UInt64 := if (c == 4 || c == 5) && last == 0 then 1 else 0
      let p : UInt64 := if q == 0 && (c == 0 || c == 2 || c == 4) then 1 else 0
      let o := if p == 1 then line x s1 e1 l w1 y.o else y.o
      let w := if p == 1 then 1 - l else w1
      let an1 : UInt64 := y.an
      let aq1 := y.aq
      let fl : UInt64 := if an1 != 0 && c != 6 && c != 7 then 1 else 0
      let o := if fl == 1 then shown 1099511627776 x aq1 0 an1 (if w == 1 then put o 10 else o) else o
      let w := if fl == 1 then 0 else w
      if c == 2 then put (if w == 1 then put o 10 else o) 0 else
      if (c == 4 || c == 5) && more == 0 then put o 0 else
      if c == 6 || c == 7 then
        if dc == 0 then put o 4 else go n x q i1 e f h he1 w y.b y.t s1 y.r y.k o aq1 an1 (if c == 7 then y.jr else 0) 2 e1 last l (dc - 1) y.sf y.lp
      else
      let md1 : UInt64 := if c == 5 then 1 else 0
      let rj1 : UInt64 := if more == 1 then y.jr else 0
      go n x q i1 e f (h + 1) he1 w y.b y.t s1 y.r y.k o aq1 0 rj1 md1 e1 0 0 dc 0 y.lp
    else if f < len x then
      let e1 : UInt64 := f + 4 + size x f
      go n x q (f + 4) e1 (nextFile (len' x) x e1) h he w b t s r hb o aq an rj md ps lt lf dc sf lp
    else put o 0
-- where the script of the first -e stands, 0 if there is none
def firstE : Nat → Buf → UInt64 → UInt64
  | 0, a, j => 0
  | n + 1, a, j => if j < bsize a then (if bget a j == 101 then bget a (j + 1) else firstE n a (j + 2)) else 0
-- 1 if the script at i starts with the line `#n`
def hashN (x : List UInt8) (i : UInt64) : UInt64 := if rd x i == 35 && rd x (i + 1) == 110 && (rd x (i + 2) == 0 || rd x (i + 2) == 10) then 1 else 0
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := getAll (len' x) x 1 e 0xc400000000020 0x2000000000 0 bnew
  let p := g.ops
  let a := g.b
  let many := flag x 101 a
  if p == 0 || many == 0 && p == e then put [] 1 else
  let k : UInt64 := if flag x 69 a == 1 || flag x 114 a == 1 then 1 else 0
  let s0 : UInt64 := if many == 1 then firstE (len' x) a 0 else p
  let quiet : UInt64 := if flag x 110 a == 1 || hashN x s0 == 1 then 1 else 0
  let r := if many == 1 then scripts (len' x) x k 0 a bnew bnew else script (len' x) x k 0 p bnew bnew
  let i := r.i
  if i == 0 || 65536 < bsize r.b + 4 || labelsThere 1152921504606846976 x r.t 0 == 0 then put [] 1 else
  let f : UInt64 := nextFile (len' x) x e
  go 1125899906842624 x quiet f f f 1 0 0 (dup 65536 0 (bsize r.b) r.b) r.t bnew bnew bnew [] bnew 0 0 0 0 0 0 4294967296 0 4611686018427387904
