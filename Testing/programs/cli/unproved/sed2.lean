-- sed [-nEr] SCRIPT [FILE ..], or -e SCRIPT once or more instead of SCRIPT. A script is commands with `;`, blanks or newlines between them: [ADDRESS[,ADDRESS]][!]COMMAND. ADDRESS: a line number, $, /PATTERN/ or \cPATTERNc. COMMAND: d p q = n N h H g G x P D, { and }, :LABEL, b and t with a LABEL or without, y/ABC/XYZ/, a i c with a text, and s/PATTERN/NEW/ with the flags g, p and a number; # up to the end of the line is a comment.
-- lib: Text Args AllOpts Print Say Lit Class Files Pat First Groups Read ReadIn
-- stdin: no
-- args: count
-- files: after e nErse:
-- status: reason
def flag (x : List UInt8) (c : UInt64) (b : Buf) : UInt64 := flagIn (len' x) c 0 b
-- The script stands in a buffer x or z of 2000000 numbers, from 1 on, with a 0 behind it. It is read into a table and the patterns
def argEndIn : Nat → Buf → UInt64 → UInt64
  | 0, h, i => i
  | n + 1, h, i => if low8 h i == 0 then i else argEndIn n h (i + 1)
def blanksIn : Nat → Buf → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if low8 x i == 32 || low8 x i == 9 then blanksIn n x (i + 1) else i
-- 1 if c can stand around a pattern: no letter, digit, `_`, blank, newline or backslash
def fence (c : UInt64) : UInt64 := if wordByte c == 1 || c < 33 || c == 92 then 0 else 1
-- 1 if a backslash before c changes what c means in a pattern: ( ) { } | + ? < > . * [ ] ^ $ ' and the other quote
def magic (c : UInt64) : UInt64 := if 40 ≤ c && c ≤ 43 || 123 ≤ c && c ≤ 125 || c == 63 || c == 60 || c == 62 || c == 46 || c == 91 || c == 93 || c == 94 || c == 36 || c == 39 || c == 96 then 1 else 0
-- where the next z is that ends a pattern, 0 if there is none. s: 0 outside of [ ], 1 at its start, 2 in it, else in [. .], [= =] or [: :] with this sign
def patEndIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, z, s, i => 0
  | n + 1, x, z, s, i =>
    let c : UInt64 := low8 x i
    if c == 0 || c == 10 then 0 else
    let d : UInt64 := low8 x (i + 1)
    if s == 0 then
      if c == z then i else
      if c == 92 then (if d == 0 || d == z && magic z == 1 then 0 else patEndIn n x z 0 (i + 2)) else
      if c == 91 then (if d == 94 then patEndIn n x z 1 (i + 2) else patEndIn n x z 1 (i + 1)) else patEndIn n x z 0 (i + 1)
    else if 2 < s then (if c == s && d == 93 then patEndIn n x z 2 (i + 2) else patEndIn n x z s (i + 1))
    else if c == 93 && s == 2 then patEndIn n x z 0 (i + 1)
    else if c == 91 && (d == 46 || d == 58 || d == 61) then patEndIn n x z d (i + 2)
    else patEndIn n x z 2 (i + 1)
-- the pattern from i up to the next z. In the result i is behind the z, 0 if something is wrong; the pattern ends where the buffer does
def patternIn (x : Buf) (k z i : UInt64) (b : Buf) : Cur :=
  let e : UInt64 := patEndIn 2000000 x z 0 i
  if e == 0 || e == i then { b := b, i := 0 } else
  let h : UInt64 := bsize b
  let r := readsIn 2000000 x k 1 0 65536 0 2 (h + 1) (h + 2) i e (bpush (bpush (bpush b 7) 6) 6)
  let j := r.i
  { b := r.b, i := if j == 0 then 0 else e + 1 }
-- an address. t: 0 none, 1 the line a, 2 the last line, 3 the lines with the pattern that ends before a; i is behind it, 0 if it is wrong
structure Place where
  b : Buf
  t : UInt64
  a : UInt64
  i : UInt64
def placeIn (x : Buf) (k i : UInt64) (b : Buf) : Place :=
  let c : UInt64 := low8 x i
  if c == 36 then { b := b, t := 2, a := 0, i := i + 1 } else
  if 48 ≤ c && c ≤ 57 then
    let p := digitsIn 2000000 x i (argEndIn 2000000 x i) 0
    { b := b, t := 1, a := p.c, i := if p.c == 0 then 0 else p.to } else
  let z : UInt64 := if c == 92 then low8 x (i + 1) else c
  if c == 47 || c == 92 then
    if fence z == 0 then { b := b, t := 0, a := 0, i := 0 } else
    let r := patternIn x k z (if c == 92 then i + 2 else i + 1) b
    let j := r.i
    let h := bsize r.b
    { b := r.b, t := 3, a := h, i := j }
  else { b := b, t := 0, a := 0, i := i }
-- the address behind the comma at i, or none if there is no comma
def secondIn (x : Buf) (k p i : UInt64) (b : Buf) : Place :=
  if p == 0 || low8 x i != 44 then { b := b, t := 0, a := 0, i := i } else
  let r := placeIn x k (blanksIn 2000000 x (i + 1)) b
  let t := r.t
  let a := r.a
  let j := r.i
  { b := r.b, t := t, a := a, i := if t == 0 then 0 else j }
-- what \c stands for in the new text, 256 if it is refused. Not for a group, \1 to \9
def plainOf (c : UInt64) : UInt64 := if letter c != 0 then letter c else if c == 0 || wordByte c == 1 then 256 else c
def groupSign (c : UInt64) : UInt64 := if 49 ≤ c && c ≤ 57 then 1 else 0
-- the z that ends the new text, 0 if there is none or if something is wrong
def newEndIn : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, z, i => 0
  | n + 1, x, z, i =>
    let c : UInt64 := low8 x i
    if c == 0 || c == 10 then 0 else if c == z then i else
    if c == 92 then (if groupSign (low8 x (i + 1)) == 0 && plainOf (low8 x (i + 1)) == 256 then 0 else newEndIn n x z (i + 2)) else newEndIn n x z (i + 1)
-- 1 if the pattern that ends before h has all groups that the new text i .. e - 1 speaks of
def groupsThereIn : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, h, i, e, b => 0
  | n + 1, x, h, i, e, b =>
    if i < e then
      if low8 x i == 92 then (if groupSign (low8 x (i + 1)) == 1 && markOf 10 b h (low8 x (i + 1) - 48) 1099511627776 == 0 then 0 else groupsThereIn n x h (i + 2) e b)
      else groupsThereIn n x h (i + 1) e b
    else 1
-- the flags of s: which match is the first to be replaced (0: nothing said), g, p; i is behind them, 0 if one comes twice
structure Flags where
  k : UInt64
  g : UInt64
  p : UInt64
  i : UInt64
def flagsIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Flags
  | 0, x, k, g, p, i => { k := k, g := g, p := p, i := 0 }
  | n + 1, x, k, g, p, i =>
    let c : UInt64 := low8 x i
    if c == 103 then (if g == 1 then { k := k, g := g, p := p, i := 0 } else flagsIn n x k 1 p (i + 1)) else
    if c == 112 then (if p == 1 then { k := k, g := g, p := p, i := 0 } else flagsIn n x k g 1 (i + 1)) else
    if 48 ≤ c && c ≤ 57 then
      let q := digitsIn 2000000 x i (argEndIn 2000000 x i) 0
      if k != 0 || q.c == 0 then { k := k, g := g, p := p, i := 0 } else flagsIn n x q.c g p q.to
    else { k := k, g := g, p := p, i := i }
-- one command is 12 numbers in the table t: two addresses (t, a), 1 for `!`, its letter, and for s: its pattern ends before the 6th, the new text is 7th .. 8th - 1, the flags k g p. The first number also says how a range stands: 4 more in it, 8 more behind it
structure Table where
  b : Buf
  t : Buf
  i : UInt64
def row (t : Buf) (p a q c g l : UInt64) : Buf := bpush (bpush (bpush (bpush (bpush (bpush t p) a) q) c) g) l
def substIn (x : Buf) (k i p a q c g : UInt64) (b t : Buf) : Table :=
  let z : UInt64 := low8 x i
  if fence z == 0 then { b := b, t := t, i := 0 } else
  let r := patternIn x k z (i + 1) b
  let j := r.i
  let h := bsize r.b
  let e : UInt64 := if j == 0 then 0 else newEndIn 2000000 x z j
  if e == 0 then { b := r.b, t := t, i := 0 } else
  if 65536 < h || groupsThereIn 2000000 x h j e r.b == 0 then { b := r.b, t := t, i := 0 } else
  let f := flagsIn 2000000 x 0 0 0 (e + 1)
  { b := r.b, t := row (row t p a q c g 115) h j e f.k f.g f.p, i := f.i }
-- behind a command: only blanks may stand before a `;`, a newline, a `}`, a `#` or the end
def endedIn (x : Buf) (i : UInt64) : UInt64 :=
  if i == 0 then 0 else
  let j : UInt64 := blanksIn 2000000 x i
  if low8 x j == 0 || low8 x j == 10 || low8 x j == 59 || low8 x j == 125 || low8 x j == 35 then j else 0
-- the z that ends a text of y, 0 if there is none or if something is wrong; k: so many signs before it
structure Count where
  i : UInt64
  k : UInt64
def bytesEndIn : Nat → Buf → UInt64 → UInt64 → UInt64 → Count
  | 0, x, z, i, k => { i := 0, k := k }
  | n + 1, x, z, i, k =>
    let c : UInt64 := low8 x i
    if c == 0 || c == 10 then { i := 0, k := k } else if c == z then { i := i, k := k } else
    if c == 92 then (if plainOf (low8 x (i + 1)) == 256 then { i := 0, k := k } else bytesEndIn n x z (i + 2) (k + 1)) else bytesEndIn n x z (i + 1) (k + 1)
-- behind the letter y. In the table: where the two texts begin
def swapsIn (x : Buf) (i p a q c g : UInt64) (t : Buf) : Cur :=
  let z : UInt64 := low8 x i
  if fence z == 0 then { b := t, i := 0 } else
  let r := bytesEndIn 2000000 x z (i + 1) 0
  let j := r.i
  if j == 0 then { b := t, i := 0 } else
  let y := bytesEndIn 2000000 x z (j + 1) 0
  let e := y.i
  if e == 0 || r.k != y.k then { b := t, i := 0 } else { b := row (row t p a q c g 121) (i + 1) (j + 1) 0 0 0 0, i := endedIn x (e + 1) }
-- the end of a text of a, i, c; 0 if something is wrong
def textEndIn : Nat → Buf → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i =>
    let c : UInt64 := low8 x i
    if c == 0 || c == 10 then i else
    if c == 92 then
      let d : UInt64 := low8 x (i + 1)
      if d == 0 || d == 99 || d == 100 || d == 111 || d == 120 then 0 else textEndIn n x (i + 2)
    else textEndIn n x (i + 1)
-- where such a text begins, i is behind the letter; 0 if there is none
def textAtIn (x : Buf) (i : UInt64) : UInt64 :=
  let j : UInt64 := blanksIn 2000000 x i
  let c : UInt64 := low8 x j
  let d : UInt64 := if c == 92 then low8 x (j + 1) else 0
  if c == 0 || c == 10 || c == 92 && d == 0 then 0 else if c == 92 then (if d == 10 then j + 2 else j + 1) else j
-- the commands without arguments; r: there are two addresses
def plainAct (l r : UInt64) : UInt64 := if l == 100 || l == 112 || l == 61 || l == 113 && r == 0 || l == 110 || l == 78 || l == 104 || l == 72 || l == 103 || l == 71 || l == 120 || l == 80 || l == 68 then 1 else 0
-- the end of the letters, digits and `_` from i on
def wordEnd : Nat → Buf → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if wordByte (low8 x i) == 1 then wordEnd n x (i + 1) else i
def commandIn (x : Buf) (k i : UInt64) (b t : Buf) : Table :=
  let r := placeIn x k i b
  let p := r.t
  let a := r.a
  let i1 := r.i
  if i1 == 0 then { b := r.b, t := t, i := 0 } else
  let r := secondIn x k p (blanksIn 2000000 x i1) r.b
  let q := r.t
  let c := r.a
  let i2 := r.i
  if i2 == 0 then { b := r.b, t := t, i := 0 } else
  let j : UInt64 := blanksIn 2000000 x i2
  let g : UInt64 := if low8 x j == 33 then 1 else 0
  let j : UInt64 := if g == 1 then blanksIn 2000000 x (j + 1) else j
  let l : UInt64 := low8 x j
  if l == 123 then { b := r.b, t := row (row t p a q c g l) 0 0 0 0 0 0, i := j + 1 } else
  if l == 97 || l == 105 || l == 99 then
    let s : UInt64 := textAtIn x (j + 1)
    let e : UInt64 := if s == 0 then 0 else textEndIn 2000000 x s
    { b := r.b, t := row (row t p a q c g l) s e 0 0 0 0, i := e }
  else if l == 125 then { b := r.b, t := row (row t p a q c g l) 0 0 0 0 0 0, i := if p == 0 && g == 0 then endedIn x (j + 1) else 0 } else
  if l == 58 || l == 98 || l == 116 then
    let s : UInt64 := blanksIn 2000000 x (j + 1)
    let e : UInt64 := wordEnd 2000000 x s
    { b := r.b, t := row (row t p a q c g l) s e 0 0 0 0, i := if l == 58 && (p != 0 || g == 1 || s == e) then 0 else endedIn x e }
  else if l == 115 then
    let y := substIn x k (j + 1) p a q c g r.b t
    let i3 := y.i
    { b := y.b, t := y.t, i := endedIn x i3 }
  else if l == 121 then
    let y := swapsIn x (j + 1) p a q c g t
    let i3 := y.i
    { b := r.b, t := y.b, i := i3 }
  else if plainAct l q == 1 then { b := r.b, t := row (row t p a q c g l) 0 0 0 0 0 0, i := endedIn x (j + 1) }
  else { b := r.b, t := t, i := 0 }
-- the newline at or behind i, or the end
def lineOverIn : Nat → Buf → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if low8 x i == 0 || low8 x i == 10 then i else lineOverIn n x (i + 1)
-- all commands from i up to the 0 byte; d: so many { are open. i is 0 if something is wrong
def scriptIn : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf → Table
  | 0, x, k, i, d, b, t => { b := b, t := t, i := 0 }
  | n + 1, x, k, i, d, b, t =>
    let c : UInt64 := low8 x i
    if c == 0 then { b := b, t := t, i := if d == 0 then i else 0 } else
    if c == 32 || c == 9 || c == 10 || c == 59 then scriptIn n x k (i + 1) d b t else
    if c == 35 then scriptIn n x k (lineOverIn 2000000 x i) d b t else
    let h : UInt64 := bsize t
    let r := commandIn x k i b t
    let j := r.i
    if j == 0 then { b := r.b, t := r.t, i := 0 } else
    let l : UInt64 := bget r.t (h + 5)
    if l == 125 && d == 0 then { b := r.b, t := r.t, i := 0 } else scriptIn n x k j (if l == 123 then d + 1 else if l == 125 then d - 1 else d) r.b r.t
-- 1 if the texts i .. e - 1 and j .. f - 1 of the script are equal
def sameWord : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, z, i, e, j, f => 0
  | n + 1, z, i, e, j, f => if i < e && j < f then (if low8 z i == low8 z j then sameWord n z (i + 1) e (j + 1) f else 0) else if i < e || j < f then 0 else 1
-- the label i .. e - 1 in the table from j on: i is where it stands first (the end of the table if it is not there), k: how often
def findLabel : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Count
  | 0, z, t, i, e, j => { i := j, k := 0 }
  | n + 1, z, t, i, e, j =>
    if j < bsize t then
      let r := findLabel n z t i e (j + 12)
      let u := r.i
      let k := r.k
      if bget t (j + 5) == 58 && sameWord 2000000 z i e (bget t (j + 6)) (bget t (j + 7)) == 1 then { i := j, k := k + 1 } else { i := u, k := k }
    else { i := j, k := 0 }
-- from j on: every b and t gets the place where it goes; i is 0 if a label is missing or there twice
def joinLabels : Nat → Buf → UInt64 → Buf → Cur
  | 0, z, j, t => { b := t, i := 0 }
  | n + 1, z, j, t =>
    if j < bsize t then
      let c : UInt64 := bget t (j + 5)
      if c != 58 && c != 98 && c != 116 then joinLabels n z (j + 12) t else
      let i : UInt64 := bget t (j + 6)
      let e : UInt64 := bget t (j + 7)
      if i == e then joinLabels n z (j + 12) (let k : UInt64 := bsize t; bset t (j + 8) k) else
      let r := findLabel 2000000 z t i e 0
      let u := r.i
      let k := r.k
      if k == 0 || c == 58 && k != 1 then { b := t, i := 0 } else joinLabels n z (j + 12) (bset t (j + 8) u)
    else { b := t, i := 1 }
-- where the block that is open at j ends: behind its }; d blocks are open in it
def blockEnd : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, d, j => j
  | n + 1, t, d, j =>
    if j < bsize t then
      let c : UInt64 := bget t (j + 5)
      if c == 125 then (if d == 0 then j + 12 else blockEnd n t (d - 1) (j + 12)) else blockEnd n t (if c == 123 then d + 1 else d) (j + 12)
    else j
-- the line under work is the first e numbers of a buffer. Write c at the place w, which is in the buffer or just behind it
def write (r : Buf) (w c : UInt64) : Buf := if w < bsize r then bset r w c else bpush r c
def load : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, j, w, s => s
  | n + 1, x, i, j, w, s => if i < j then load n x (i + 1) j (w + 1) (write s w (rd x i)) else s
-- the texts behind the options -e go to z, from w on, with a newline before each; i: the place behind them
-- k zeros behind b
def zerosN : Nat → UInt64 → Buf → Buf
  | 0, k, b => b
  | n + 1, k, b => if k == 0 then b else zerosN n (k - 1) (bpush b 0)
def joined : Nat → List UInt8 → UInt64 → Buf → UInt64 → Buf → Cur
  | 0, x, j, a, w, z => { b := z, i := w }
  | n + 1, x, j, a, w, z =>
    if j < bsize a then
      let i : UInt64 := bget a (j + 1)
      let e : UInt64 := argEnd (len' x) x i
      if bget a j == 101 then joined n x (j + 2) a (w + 1 + (e - i)) (load (len' x) x i e (w + 1) (write z w 10)) else joined n x (j + 2) a w z
    else { b := z, i := w }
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
def putNewIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Done
  | 0, x, z, h, e, i, j, p, q, w, b, s, r => { b := b, r := r, e := w, y := 1 }
  | n + 1, x, z, h, e, i, j, p, q, w, b, s, r =>
    if i < j && w < 274877906944 then
      let c : UInt64 := low8 x i
      if c == 38 then putNewIn n x z h e (i + 1) j p q (w + (q - p)) b s (carry 1099511627776 s p q w r) else
      if c == 92 then
        if groupSign (low8 x (i + 1)) == 1 then
          let g := group s e h z (low8 x (i + 1) - 48) p q b
          let p1 := g.p
          let q1 := g.q
          putNewIn n x z h e (i + 2) j p q (w + (q1 - p1)) g.b s (carry 1099511627776 s p1 q1 w r)
        else putNewIn n x z h e (i + 2) j p q (w + 1) b s (write r w (plainOf (low8 x (i + 1))))
      else putNewIn n x z h e (i + 1) j p q (w + 1) b s (write r w c)
    else { b := b, r := r, e := w, y := 1 }
def changeIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Done
  | 0, x, z, i, j, g, e, a, u, k, y, w, b, s, r => { b := b, r := r, e := w, y := y }
  | n + 1, x, z, i, j, g, e, a, u, k, y, w, b, s, r =>
    let m := first s z 0 a e b
    let mk := m.k
    let q := m.t
    let p : UInt64 := e + 1 - mk
    if mk == 0 then { b := m.b, r := carry 1099511627776 s a e w r, e := w + (e - a), y := y } else
    if u == 1 && p == a && q == a then
      (if a < e then changeIn n x z i j g e (a + 1) 0 k y (w + 1) m.b s (write r w (bget s a)) else { b := m.b, r := r, e := w, y := y }) else
    if 1 < k then changeIn n x z i j g e q 1 (k - 1) y (w + (q - a)) m.b s (carry 1099511627776 s a q w r) else
    let h : UInt64 := bsize m.b / 2
    let f := putNewIn 2000000 x z h e i j p q (w + (p - a)) m.b s (carry 1099511627776 s a p w r)
    let l := f.e
    if !(l < 274877906944) then { b := f.b, r := f.r, e := l, y := 1 } else
    if g == 1 then changeIn n x z i j g e q 1 k 1 l f.b s f.r else { b := f.b, r := carry 1099511627776 s q e l f.r, e := l + (e - q), y := 1 }
-- does the address (t, a) mean this line, the number h? last: 1 if it is the last one
def meant (t a h last e : UInt64) (s b : Buf) : Hit :=
  if t == 1 then { b := b, ok := if h == a then 1 else 0 } else
  if t == 2 then { b := b, ok := last } else
  let r := first s a 0 0 e b
  let k := r.k
  { b := r.b, ok := if k == 0 then 0 else 1 }
-- is the command at j of the table for this line?
structure Turn where
  b : Buf
  t : Buf
  ok : UInt64
def chosen (j h last e : UInt64) (s b t : Buf) : Turn :=
  let p : UInt64 := bget t j
  let a : UInt64 := bget t (j + 1)
  let q : UInt64 := bget t (j + 2)
  let c : UInt64 := bget t (j + 3)
  if p == 0 then { b := b, t := t, ok := 1 } else
  if q == 0 then (let r := meant p a h last e s b; let k := r.ok; { b := r.b, t := t, ok := k }) else
  if 7 < p then { b := b, t := t, ok := 0 } else
  if 3 < p then
    let over : UInt64 := if p == 5 then 9 else p - 4
    if q == 1 then { b := b, t := if h < c then t else bset t j over, ok := if h ≤ c then 1 else 0 } else
    let r := meant q c h last e s b
    let k := r.ok
    { b := r.b, t := if k == 1 then bset t j over else t, ok := 1 } else
  if p == 1 then
    if h < a || q == 1 && h != a && c < h then { b := b, t := t, ok := 0 } else { b := b, t := bset t j (if q == 1 && c ≤ h || q == 2 && last == 1 then 9 else 5), ok := 1 } else
  let r := meant p a h last e s b
  let k := r.ok
  { b := r.b, t := if k == 1 && !(q == 1 && c ≤ h || q == 2 && last == 1) then bset t j (p + 4) else t, ok := k }
-- print the line; w is 1 if a newline is owed: the last line has none at its end (l is 0), and one is needed only if something follows
def line (x : List UInt8) (s : Buf) (e l w : UInt64) (o : List UInt8) : List UInt8 :=
  let o := shown 1099511627776 x s 0 e (if w == 1 then put o 10 else o)
  if l == 1 then put o 10 else o
-- The state. b: the patterns, t: the table, s: the line under work, h: the line that `h` keeps, r: a spare one, a: the commands `a` whose texts are to come. The cells of v: 0 the length of s, 1 it has a newline, 2 and 3 the same for h, 4 the length of a, 5 .. 6 what has not been read of this file, 7 the next file, 8 the number of the line, 9 a newline is owed, 10 how the commands ended: 0 at the end, 1 d, 2 q, 3 a line got too long, 5 too many steps; 11: 1 if an s has replaced something since the line was read or a t went off
structure Sed where
  b : Buf
  t : Buf
  s : Buf
  h : Buf
  r : Buf
  a : Buf
  v : Buf
  o : List UInt8
def cell (S : Sed) (i c : UInt64) : Sed := { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := S.a, v := bset S.v i c, o := S.o }
-- the first e numbers go out as a line; l: with a newline
def outR (x : List UInt8) (e l : UInt64) (S : Sed) : Sed :=
  let w : UInt64 := bget S.v 9
  { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := S.a, v := bset S.v 9 (1 - l), o := line x S.s e l w S.o }
def showR (x : List UInt8) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let l : UInt64 := bget S.v 1
  outR x e l S
-- the first newline in the numbers p .. e - 1, or e
def nlAt : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, s, p, e => e
  | n + 1, s, p, e => if p < e then (if bget s p == 10 then p else nlAt n s (p + 1) e) else e
def headR (x : List UInt8) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let p : UInt64 := nlAt 1099511627776 S.s 0 e
  let l : UInt64 := if p < e then 1 else bget S.v 1
  outR x p l S
-- the line without what stands up to p
def tailR (p : UInt64) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  { b := S.b, t := S.t, s := carry 1099511627776 S.s (p + 1) e 0 S.r, h := S.h, r := S.s, a := S.a, v := bset S.v 0 (e - (p + 1)), o := S.o }
-- the line goes out, if q is not 1 (-n)
def quietR (x : List UInt8) (q : UInt64) (S : Sed) : Sed := if q == 1 then S else showR x S
-- the text i .. e - 1 of the script (x is not used: nano takes the first list for the input)
def plainTextIn : Nat → List UInt8 → Buf → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, z, i, e, o => o
  | n + 1, x, z, i, e, o =>
    if i < e then
      let c : UInt64 := low8 z i
      let d : UInt64 := low8 z (i + 1)
      if c == 92 then plainTextIn n x z (i + 2) e (put o (if letter d != 0 then letter d else d)) else plainTextIn n x z (i + 1) e (put o c)
    else o
def textR (x : List UInt8) (z : Buf) (i e : UInt64) (S : Sed) : Sed :=
  let w : UInt64 := bget S.v 9
  { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := S.a, v := bset S.v 9 0, o := put (plainTextIn 2000000 x z i e (if w == 1 then put S.o 10 else S.o)) 10 }
-- the text of the command `c` at j: for a range only at its end
def cutR (x : List UInt8) (z : Buf) (j : UInt64) (S : Sed) : Sed :=
  if 3 < bget S.t j && bget S.t j < 8 then S else textR x z (bget S.t (j + 6)) (bget S.t (j + 7)) S
-- the texts of the commands `a`, from the k-th on
def flushR : Nat → List UInt8 → Buf → UInt64 → Sed → Sed
  | 0, x, z, k, S => S
  | n + 1, x, z, k, S =>
    let j : UInt64 := bget S.a k
    let i : UInt64 := bget S.t (j + 6)
    let e : UInt64 := bget S.t (j + 7)
    if k < bget S.v 4 then flushR n x z (k + 1) (textR x z i e S) else cell S 4 0
-- where the next file is that has something in it, from i on
def nextFile : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if i < len x && size x i == 0 then nextFile n x (i + 4) else i
-- the bytes i .. e - 1 of this file have not been read, f is the next one; at the end of this one the next one is begun
def onward (x : List UInt8) (i e f : UInt64) (S : Sed) : Sed :=
  let g : UInt64 := if i < e || !(f < len x) then 0 else 1
  let i1 : UInt64 := if g == 1 then f + 4 else i
  let e1 : UInt64 := if g == 1 then f + 4 + size x f else e
  let f1 : UInt64 := if g == 1 then nextFile (len' x) x (f + 4 + size x f) else f
  { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := S.a, v := bset (bset (bset S.v 5 i1) 6 e1) 7 f1, o := S.o }
-- the next line comes behind the first w numbers of s
def nextR (x : List UInt8) (w : UInt64) (S : Sed) : Sed :=
  let i : UInt64 := bget S.v 5
  let e : UInt64 := bget S.v 6
  let f : UInt64 := bget S.v 7
  let j : UInt64 := lineEnd (len' x) x i e
  let l : UInt64 := if j == e && !(f < len x) then 0 else 1
  let n : UInt64 := bget S.v 8 + 1
  let c : UInt64 := w + (j - i)
  onward x (nextLine j e) e f { b := S.b, t := S.t, s := load (len' x) x i j w S.s, h := S.h, r := S.r, a := S.a, v := bset (bset (bset (bset S.v 0 c) 1 l) 8 n) 11 0, o := S.o }
def substR (x : List UInt8) (z : Buf) (j : UInt64) (S : Sed) : Sed :=
  let p : UInt64 := bget S.t (j + 11)
  let e : UInt64 := bget S.v 0
  let d := changeIn 1099511627776 z (bget S.t (j + 6)) (bget S.t (j + 7)) (bget S.t (j + 8)) (bget S.t (j + 10)) e 0 0 (bget S.t (j + 9)) 0 0 S.b S.s S.r
  let f := d.e
  let u := d.y
  let g : UInt64 := if !(f < 274877906944) then 3 else 0
  let k : UInt64 := if u == 1 then 1 else bget S.v 11
  let S : Sed := { b := d.b, t := S.t, s := d.r, h := S.h, r := S.s, a := S.a, v := bset (bset (bset S.v 0 f) 10 g) 11 k, o := S.o }
  if g == 0 && u == 1 && p == 1 then showR x S else S
-- what y makes of c: its texts begin at i and j and end with q; the last of two equal signs counts
def swapOfIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, z, q, i, j, c, a => a
  | n + 1, z, q, i, j, c, a =>
    let k : UInt64 := low8 z i
    let l : UInt64 := low8 z j
    if k == q then a else
    let from1 : UInt64 := if k == 92 then plainOf (low8 z (i + 1)) else k
    let to1 : UInt64 := if l == 92 then plainOf (low8 z (j + 1)) else l
    swapOfIn n z q (if k == 92 then i + 2 else i + 1) (if l == 92 then j + 2 else j + 1) c (if from1 == c then to1 else a)
def swapAll : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, z, i, j, p, e, s => s
  | n + 1, z, i, j, p, e, s => if p < e then swapAll n z i j (p + 1) e (let c : UInt64 := bget s p; bset s p (swapOfIn 2000000 z (low8 z (i - 1)) i j c c)) else s
def swapR (z : Buf) (i j : UInt64) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  { b := S.b, t := S.t, s := swapAll 1099511627776 z i j 0 e S.s, h := S.h, r := S.r, a := S.a, v := S.v, o := S.o }
-- h, H: the line behind the first w numbers of h; g, G: the other way round
def holdR (w : UInt64) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let l : UInt64 := bget S.v 1
  { b := S.b, t := S.t, s := S.s, h := carry 1099511627776 S.s 0 e w S.h, r := S.r, a := S.a, v := bset (bset S.v 2 (w + e)) 3 l, o := S.o }
def getR (w : UInt64) (S : Sed) : Sed :=
  let g : UInt64 := bget S.v 2
  let l : UInt64 := bget S.v 3
  { b := S.b, t := S.t, s := carry 1099511627776 S.h 0 g w S.s, h := S.h, r := S.r, a := S.a, v := bset (bset S.v 0 (w + g)) 1 l, o := S.o }
def turnR (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let l : UInt64 := bget S.v 1
  let g : UInt64 := bget S.v 2
  let k : UInt64 := bget S.v 3
  { b := S.b, t := S.t, s := S.h, h := S.s, r := S.r, a := S.a, v := bset (bset (bset (bset S.v 0 g) 1 k) 2 e) 3 l, o := S.o }
-- a newline at the end of the line under work, or of the one that is kept
def nlS (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  { b := S.b, t := S.t, s := write S.s e 10, h := S.h, r := S.r, a := S.a, v := S.v, o := S.o }
def nlH (S : Sed) : Sed :=
  let g : UInt64 := bget S.v 2
  { b := S.b, t := S.t, s := S.s, h := write S.h g 10, r := S.r, a := S.a, v := S.v, o := S.o }
def lateR (j : UInt64) (S : Sed) : Sed :=
  let k : UInt64 := bget S.v 4
  { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := write S.a k j, v := bset S.v 4 (k + 1), o := S.o }
def countR (x : List UInt8) (S : Sed) : Sed :=
  let n : UInt64 := bget S.v 8
  let w : UInt64 := bget S.v 9
  { b := S.b, t := S.t, s := S.s, h := S.h, r := S.r, a := S.a, v := bset S.v 9 0, o := put (dec 20 x n (if w == 1 then put S.o 10 else S.o)) 10 }
-- the command c at j of the table, which is for this line. x: the input, z: the script, q: 1 for -n. In the result cell 10 is 0 if the next command follows
def act (x : List UInt8) (z : Buf) (q j c : UInt64) (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let g : UInt64 := bget S.v 2
  if c == 112 then showR x S else
  if c == 80 then headR x S else
  if c == 115 then substR x z j S else
  if c == 100 then cell S 10 1 else
  if c == 113 then cell S 10 2 else
  if c == 61 then countR x S else
  if c == 121 then swapR z (bget S.t (j + 6)) (bget S.t (j + 7)) S else
  if c == 97 then lateR j S else
  if c == 105 then textR x z (bget S.t (j + 6)) (bget S.t (j + 7)) S else
  if c == 99 then cell (cutR x z j S) 10 1 else
  if c == 104 then holdR 0 S else
  if c == 103 then getR 0 S else
  if c == 120 then turnR S else
  if c == 72 then (if !(g + 1 + e < 274877906944) then cell S 10 3 else holdR (g + 1) (nlH S)) else
  if c == 71 then (if !(e + 1 + g < 274877906944) then cell S 10 3 else getR (e + 1) (nlS S)) else
  if c == 110 || c == 78 then
    if !(bget S.v 5 < bget S.v 6) then cell S 10 4 else
    if c == 110 then nextR x 0 (flushR 1099511627776 x z 0 (quietR x q S)) else
    if !(e + 1 + (lineEnd (len' x) x (bget S.v 5) (bget S.v 6) - bget S.v 5) < 274877906944) then cell S 10 3 else nextR x (e + 1) (nlS (flushR 1099511627776 x z 0 S))
  else S
-- D: up to the first newline, then all commands again; without a newline it is d
def cutHead (S : Sed) : Sed :=
  let e : UInt64 := bget S.v 0
  let p : UInt64 := nlAt 1099511627776 S.s 0 e
  if p < e then tailR p S else cell S 10 1
-- all commands from j on for one line
def commands : Nat → List UInt8 → Buf → UInt64 → UInt64 → Sed → Sed
  | 0, x, z, q, j, S => cell S 10 5
  | n + 1, x, z, q, j, S =>
    if j < bsize S.t then
      let c : UInt64 := bget S.t (j + 5)
      let y := chosen j (bget S.v 8) (if bget S.v 5 < bget S.v 6 then 0 else 1) (bget S.v 0) S.s S.b S.t
      let k := y.ok
      let S : Sed := { b := y.b, t := y.t, s := S.s, h := S.h, r := S.r, a := S.a, v := S.v, o := S.o }
      if k == bget S.t (j + 4) then commands n x z q (if c == 123 then blockEnd 1099511627776 S.t 0 (j + 12) else j + 12) S else
      if c == 98 then commands n x z q (bget S.t (j + 8)) S else
      if c == 116 then (if bget S.v 11 == 1 then commands n x z q (bget S.t (j + 8)) (cell S 11 0) else commands n x z q (j + 12) S) else
      if c == 68 then
        let S := cutHead S
        if bget S.v 10 != 0 then S else commands n x z q 0 S
      else
      let S := act x z q j c S
      if bget S.v 10 != 0 then S else commands n x z q (j + 12) S
    else S
-- why there is no output: the text of the reason k, a 1 that says so, and the status
def reason (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 1 then say 8 x 26478 (say 8 x 8030612066813943918 (say 8 x 8028075837014175329 o)) else  -- an option is wrong
  if k == 2 then say 8 x 29808 (say 8 x 7598244867444010528 (say 8 x 8316213806999365748 o)) else  -- there is no script
  if k == 3 then say 8 x 113724013420655 (say 8 x 8031079715565499504 (say 8 x 7598244867443353716 o)) else  -- the script is too long
  if k == 4 then say 8 x 1702257000 (say 8 x 2338616625293649263 (say 8 x 7214876989933515625 (say 8 x 7526676561465472032 (say 8 x 7453010330695069039 (say 8 x 8295757393182400628 (say 8 x 7575180394843891047 (say 8 x 8241987679629046816 (say 8 x 7310011937179202149 (say 8 x 8391439139906745449 (say 8 x 2338053340533321327 (say 8 x 8248096922609415280 (say 8 x 7598244867443353716 o)))))))))))) else  -- the script is wrong, or its patterns are too large, or it uses something that this sed does not have
  if k == 5 then say 8 x 7305798982295381362 (say 8 x 7307218078132674676 (say 8 x 7575180394843891566 (say 8 x 7598543892943762281 (say 8 x 2336353779914121313 o)))) else  -- a label is missing, or it is there twice
  if k == 7 then say 8 x 6778479 (say 8 x 7791349879831295087 (say 8 x 7431050910050820193 o)) else  -- a line got too long
  say 8 x 4158053 (say 8 x 8531260744990597232 (say 8 x 8029755547273161074 (say 8 x 7166107051992817779 (say 8 x 7309170809843838569 (say 8 x 7791338880336163439 (say 8 x 7359008717699052320 (say 8 x 8750038247350955892 o)))))))  -- too many steps for one line; does the script loop for ever?
def why (x : List UInt8) (k : UInt64) : List UInt8 := put (put (put (reason x k (say 8 x 138418611571 [])) 10) 1) (if k == 7 then 4 else if k == 8 then 5 else 1)
def done (o : Bytes) : Bytes := put (put o 0) 0
-- line after line; q: 1 for -n
def go : Nat → List UInt8 → Buf → UInt64 → Sed → List UInt8
  | 0, x, z, q, S => done S.o
  | n + 1, x, z, q, S =>
    if !(bget S.v 5 < bget S.v 6) then done S.o else
    let S := commands 1099511627776 x z q 0 (nextR x 0 S)
    let c : UInt64 := bget S.v 10
    if c == 3 then why x 7 else if c == 5 then why x 8 else
    let S := flushR 1099511627776 x z 0 (quietR x (if c == 1 then 1 else q) S)
    if c == 2 then done (if bget S.v 9 == 1 then put S.o 10 else S.o) else go n x z q (cell S 10 0)
-- the script goes to z: the texts behind -e (many is 1), or the argument at p
def theScript (x : List UInt8) (many p : UInt64) (a z : Buf) : Cur :=
  if many == 1 then joined (len' x) x 0 a 0 z else
  let j : UInt64 := argEnd (len' x) x p
  { b := load (len' x) x p j 1 (write z 0 10), i := j - p + 1 }
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := getAll (len' x) x 1 e 0xc400000000020 0x2000000000 0 bnew
  let p := g.ops
  let a := g.b
  let many := flag x 101 a
  if p == 0 then why x 1 else if many == 0 && p == e then why x 2 else
  let k : UInt64 := if flag x 69 a == 1 || flag x 114 a == 1 then 1 else 0
  let y := theScript x many p a (zerosN 1099511627776 2000000 bnew)
  let w := y.i
  if 1000000 < w then why x 3 else
  let z := y.b
  let r := scriptIn 2000000 z k 1 0 bnew bnew
  let i := r.i
  if i == 0 || 65536 < bsize r.b + 4 then why x 4 else
  let g := joinLabels 2000000 z 0 r.t
  let i := g.i
  if i == 0 then why x 5 else
  let q : UInt64 := if flag x 110 a == 1 || low8 z 1 == 35 && low8 z 2 == 110 then 1 else 0
  let f : UInt64 := nextFile (len' x) x e
  go (len' x) x z q (onward x f f f { b := dup 65536 0 (bsize r.b) r.b, t := g.b, s := bnew, h := bnew, r := bnew, a := bnew, v := row (row bnew 0 1 0 1 0 0) 0 0 0 0 0 0, o := [] })
