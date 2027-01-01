-- diff [-abcdefqu] [-C N] [-U N] FILE1 FILE2: how to change FILE1 into FILE2, line by line, with as few changed lines as possible: in the normal form, with -u or -U N in the unified one with 3 or N lines around each change (-c, -C N: the same in the context form; -b: blanks at the end of a line do not count, and any run of
-- blanks is like any other), with -q only that they differ; with -e as a script for ed, the last change first, and with -f as the same commands in the order of the file.
-- lib: Text Args Opts Num Print Say Files Same
-- stdin: no
-- args: count
-- files: 2
-- names: yes
-- status: last
-- the places where the lines i .. e - 1 begin, then e. A line goes up to its newline
def starts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, b => b
  | n + 1, x, i, e, b => if i < e then starts n x (nextLine (lineEnd (len' x) x i e) e) e (bpush b i) else bpush b e
-- 1 for space, tab, newline, vertical tab, form feed, return
def space (c : UInt64) : UInt64 := if c == 32 || 9 <= c && c <= 13 then 1 else 0
def blank (c : UInt64) : UInt64 := if c == 32 || c == 9 then 1 else 0
-- where the line i .. e - 1 ends without the white space at its end
def trimmed : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => e
  | n + 1, x, i, e => if i < e && space (rd x (e - 1)) == 1 then trimmed n x i (e - 1) else e
def skip : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blank (rd x i) == 1 then skip n x (i + 1) e else i
-- 1 if the two pieces are equal when a run of blanks is one blank
def alike : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => if i < e || j < d then 0 else 1
  | n + 1, x, i, e, j, d =>
    if i < e && j < d then
      (if blank (rd x i) == 1 && blank (rd x j) == 1 then alike n x (skip 1099511627776 x (i + 1) e) e (skip 1099511627776 x (j + 1) d) d else
      if rd x i == rd x j && blank (rd x i) == 0 then alike n x (i + 1) e (j + 1) d else 0)
    else if i < e || j < d then 0 else 1
-- p: the starts of the lines 0 .. a - 1 of the first file, its end, the starts of the lines 0 .. b - 1 of the second one, its end
-- Behind all that p has a 1 for -b
def equal (x : List UInt8) (p : Buf) (a i j : UInt64) : UInt64 :=
  let s : UInt64 := bget p i
  let e : UInt64 := bget p (i + 1)
  let t : UInt64 := bget p (a + 1 + j)
  let u : UInt64 := bget p (a + 2 + j)
  if bget p (bsize p - 1) == 1 then alike 1099511627776 x s (trimmed 1099511627776 x s e) t (trimmed 1099511627776 x t u)
  else same (len' x) x s e t u
-- from the lines i and j on: the first i whose line is not equal to its partner
def slide : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, a, b, i, j => i
  | n + 1, x, p, a, b, i, j => if i < a && j < b then (if equal x p a i j == 1 then slide n x p a b (i + 1) (j + 1) else i) else i
def least (p q : UInt64) : UInt64 := if p < q then p else q
-- The table t: row d has the numbers k = 0 .. d. Number k: the first i lines of FILE1 and the first j lines of FILE2, with i + d = j + 2 k, can be made equal by at most d changed lines for all i below this number, and for no others. Row d begins at d (d + 1) / 2.
-- The number k of row d; o: where row d - 1 begins
def cell (x : List UInt8) (p t : Buf) (a b o d k : UInt64) : UInt64 :=
  let u : UInt64 := if k == 0 then 0 else bget t (o + k - 1)
  let c : UInt64 := if k == d then 0 else bget t (o + k)
  let g : UInt64 := if u == 0 then c else if u + 1 < c then c else u + 1
  if g == 0 || a + d < 2 * k || b + 2 * k < d then 0 else
  let i : UInt64 := least (g - 1) (least a (b + 2 * k - d))
  slide 1099511627776 x p a b i (i + d - 2 * k) + 1
-- all rows, up to the one where both files are done; at the latest row 2000. ok is 1 if they are done there
structure Rows where
  t : Buf
  d : UInt64
  ok : UInt64
def rows : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Rows
  | 0, x, p, a, b, o, d, k, t => { t := t, d := d, ok := 0 }
  | n + 1, x, p, a, b, o, d, k, t =>
    if k ≤ d then
      let g : UInt64 := cell x p t a b o d k
      if a + d == b + 2 * k && g == a + 1 then { t := bpush t g, d := d, ok := 1 } else rows n x p a b o d (k + 1) (bpush t g)
    else if d < 2000 then rows n x p a b (o + d) (d + 1) 0 t else { t := t, d := d, ok := 0 }
-- marks: a 1 for each line of FILE1 and then of FILE2; the lines that stay get a 0. From the end i, j back to the start; o: where row d - 1 begins
def back : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, o, d, i, j, f => f
  | n + 1, t, a, o, d, i, j, f =>
    if i == 0 && j == 0 then f else
    let k : UInt64 := (i + d - j) / 2
    if 0 < d && 0 < j && k < d && i < bget t (o + k) then back n t a (o + 1 - d) (d - 1) i (j - 1) f else
    if 0 < d && 0 < i && 0 < k && i ≤ bget t (o + k - 1) then back n t a (o + 1 - d) (d - 1) (i - 1) j f else
    back n t a o d (i - 1) (j - 1) (bset (bset f (i - 1) 0) (a + j - 1) 0)
def ones : Nat → UInt64 → Buf → Buf
  | 0, k, f => f
  | n + 1, k, f => if k == 0 then f else ones n (k - 1) (bpush f 1)
-- the furthest place in the last row: k and i + 1
structure Far where
  k : UInt64
  g : UInt64
def furthest : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Far
  | 0, t, o, d, k, q, g => { k := q, g := g }
  | n + 1, t, o, d, k, q, g =>
    if k ≤ d then
      let u : UInt64 := bget t (o + k)
      if u != 0 && (g == 0 || g + k < u + q) then furthest n t o d (k + 1) k u else furthest n t o d (k + 1) q g
    else { k := q, g := g }
-- behind the lines that stay, from i, j on
def kept : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, f, a, b, i, j => i
  | n + 1, f, a, b, i, j => if i < a && j < b && bget f i == 0 && bget f (a + j) == 0 then kept n f a b (i + 1) (j + 1) else i
-- behind the marked lines, from i on
def past : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, f, i, e => i
  | n + 1, f, i, e => if i < e && bget f i == 1 then past n f (i + 1) e else i
-- the line that begins at bget p i, with the sign c in front and a blank if s is 1
def oneLine (x : List UInt8) (p : Buf) (c s i : UInt64) (o : List UInt8) : List UInt8 :=
  let e : UInt64 := bget p (i + 1)
  let o := put o c
  let o := copy (len' x) x (bget p i) e (if s == 1 then put o 32 else o)
  if rd x (e - 1) == 10 then o else say 8 x 0x0a656c69662066 (say 8 x 0x6f20646e65207461 (say 8 x 0x20656e696c77656e (say 8 x 0x206f4e205c0a o)))
def someLines : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, c, s, i, e, o => o
  | n + 1, x, p, c, s, i, e, o => if i < e then someLines n x p c s (i + 1) e (oneLine x p c s i o) else o
-- the lines i .. e - 1 as numbers from 1 on
def range (x : List UInt8) (i e : UInt64) (o : List UInt8) : List UInt8 := if e ≤ i + 1 then dec 20 x e o else dec 20 x e (put (dec 20 x (i + 1) o) 44)
def normal : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, i, j, o => o
  | n + 1, x, p, f, a, b, i, j, o =>
    let i1 : UInt64 := kept 1099511627776 f a b i j
    let j1 : UInt64 := j + (i1 - i)
    let i2 : UInt64 := past 1099511627776 f i1 a
    let j2 : UInt64 := past 1099511627776 f (a + j1) (a + b) - a
    if i1 == i2 && j1 == j2 then o else
    let o := range x i1 i2 o
    let o := put o (if i1 == i2 then 97 else if j1 == j2 then 100 else 99)
    let o := put (range x j1 j2 o) 10
    let o := someLines 1099511627776 x p 60 1 i1 i2 o
    let o := if i1 == i2 || j1 == j2 then o else say 8 x 0x0a2d2d2d o
    normal n x p f a b i2 j2 (someLines 1099511627776 x p 62 1 (a + 1 + j1) (a + 1 + j2) o)
-- where the unified piece ends that has a change at i, j: behind c lines that stay, if the next change is more than 2 c lines away
structure Spot where
  i : UInt64
  j : UInt64
def pieceEnd : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Spot
  | 0, f, a, b, c, i, j => { i := i, j := j }
  | n + 1, f, a, b, c, i, j =>
    let i2 : UInt64 := past 1099511627776 f i a
    let j2 : UInt64 := past 1099511627776 f (a + j) (a + b) - a
    let i3 : UInt64 := kept 1099511627776 f a b i2 j2
    let k : UInt64 := i3 - i2
    if i3 == a && j2 + k == b || 2 * c < k then { i := i2 + least c k, j := j2 + least c k } else pieceEnd n f a b c i3 (j2 + k)
def piece : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, i, j, e, g, o => o
  | n + 1, x, p, f, a, i, j, e, g, o =>
    if i < e && bget f i == 1 then piece n x p f a (i + 1) j e g (oneLine x p 45 0 i o) else
    if j < g && bget f (a + j) == 1 then piece n x p f a i (j + 1) e g (oneLine x p 43 0 (a + 1 + j) o) else
    if i < e then piece n x p f a (i + 1) (j + 1) e g (oneLine x p 32 0 i o) else o
def range2 (x : List UInt8) (i e : UInt64) (o : List UInt8) : List UInt8 :=
  if e == i + 1 then dec 20 x e o else dec 20 x (e - i) (put (dec 20 x (if e == i then i else i + 1) o) 44)
def unified : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, c, i, j, o => o
  | n + 1, x, p, f, a, b, c, i, j, o =>
    let i1 : UInt64 := kept 1099511627776 f a b i j
    let j1 : UInt64 := j + (i1 - i)
    if i1 == a && j1 == b then o else
    let k : UInt64 := least c (i1 - i)
    let q := pieceEnd 1099511627776 f a b c i1 j1
    let e := q.i
    let g := q.j
    let o := range2 x (i1 - k) e (say 8 x 0x2d204040 o)
    let o := range2 x (j1 - k) g (say 8 x 0x2b20 o)
    unified n x p f a b c e g (piece 1099511627776 x p f a (i1 - k) (j1 - k) e g (say 8 x 0x0a404020 o))
-- 1 if one of the lines i .. e - 1 is marked
def hit : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, f, i, e => 0
  | n + 1, f, i, e => if i < e then (if bget f i == 1 then 1 else hit n f (i + 1) e) else 0
-- one side of a context piece: the lines of FILE1 i .. e - 1, or with second 1 those of FILE2 j .. g - 1. A changed line has `!`
-- in front if the change has lines on both sides, else `-` or `+`
def sides : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, second, i, j, e, g, o => o
  | n + 1, x, p, f, a, b, second, i, j, e, g, o =>
    if i < e || j < g then
      let i2 : UInt64 := past 1099511627776 f i a
      let j2 : UInt64 := past 1099511627776 f (a + j) (a + b) - a
      if i2 == i && j2 == j then
        sides n x p f a b second (i + 1) (j + 1) e g (oneLine x p 32 1 (if second == 1 then a + 1 + j else i) o)
      else
        let o := if second == 1 then someLines 1099511627776 x p (if i2 == i then 43 else 33) 1 (a + 1 + j) (a + 1 + j2) o else someLines 1099511627776 x p (if j2 == j then 45 else 33) 1 i i2 o
        sides n x p f a b second i2 j2 e g o
    else o
def context : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, c, i, j, o => o
  | n + 1, x, p, f, a, b, c, i, j, o =>
    let i1 : UInt64 := kept 1099511627776 f a b i j
    let j1 : UInt64 := j + (i1 - i)
    if i1 == a && j1 == b then o else
    let k : UInt64 := least c (i1 - i)
    let q := pieceEnd 1099511627776 f a b c i1 j1
    let e := q.i
    let g := q.j
    let o := say 8 x 0x202a2a2a (say 8 x 0x0a2a2a2a2a2a2a2a (say 8 x 0x2a2a2a2a2a2a2a2a o))
    let o := say 8 x 0x0a2a2a2a2a20 (range x (i1 - k) e o)
    let o := if hit 1099511627776 f (i1 - k) e == 1 then sides 1099511627776 x p f a b 0 (i1 - k) (j1 - k) e g o else o
    let o := say 8 x 0x0a2d2d2d2d20 (range x (j1 - k) g (say 8 x 0x202d2d2d o))
    let o := if hit 1099511627776 f (a + (j1 - k)) (a + g) == 1 then sides 1099511627776 x p f a b 1 (i1 - k) (j1 - k) e g o else o
    context n x p f a b c e g o
-- 1 if the line that begins at bget p i is a lone `.`, which ed takes for the end of a text
def lone (x : List UInt8) (p : Buf) (i : UInt64) : UInt64 :=
  let s : UInt64 := bget p i
  let e : UInt64 := bget p (i + 1)
  if rd x s == 46 && (e == s + 1 || e == s + 2 && rd x (s + 1) == 10) then 1 else 0
-- the line as it is, with a newline if it has none
def bare (x : List UInt8) (p : Buf) (i : UInt64) (o : List UInt8) : List UInt8 :=
  let e : UInt64 := bget p (i + 1)
  let o := copy (len' x) x (bget p i) e o
  if rd x (e - 1) == 10 then o else put o 10
-- the text of a or c for ed, the lines i .. e - 1. A lone `.` goes in as `..`, and s takes one away
def edLines : Nat → List UInt8 → Buf → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, i, e, o => o
  | n + 1, x, p, i, e, o =>
    if i < e then
      if lone x p i == 1 then
        let o := say 8 x 0x2e2f730a2e0a2e2e o
        let o := say 8 x 0xa2f2f o
        if i + 1 < e then edLines n x p (i + 1) e (say 8 x 0xa61 o) else o
      else edLines n x p (i + 1) e (bare x p i o)
    else put (put o 46) 10
def bares : Nat → List UInt8 → Buf → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, i, e, o => o
  | n + 1, x, p, i, e, o => if i < e then bares n x p (i + 1) e (bare x p i o) else o
def letter (i1 i2 j1 j2 : UInt64) : UInt64 := if i1 == i2 then 97 else if j1 == j2 then 100 else 99
-- -e: the change behind the ones that follow it. a is the number of lines of FILE1
def edScript : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, i, j, o => o
  | n + 1, x, p, f, a, b, i, j, o =>
    let i1 : UInt64 := kept 1099511627776 f a b i j
    let j1 : UInt64 := j + (i1 - i)
    let i2 : UInt64 := past 1099511627776 f i1 a
    let j2 : UInt64 := past 1099511627776 f (a + j1) (a + b) - a
    if i1 == i2 && j1 == j2 then o else
    let o := edScript n x p f a b i2 j2 o
    let o := put (put (range x i1 i2 o) (letter i1 i2 j1 j2)) 10
    if j1 == j2 then o else edLines 1099511627776 x p (a + 1 + j1) (a + 1 + j2) o
def spaced (x : List UInt8) (i e : UInt64) (o : List UInt8) : List UInt8 := if e ≤ i + 1 then dec 20 x e o else dec 20 x e (put (dec 20 x (i + 1) o) 32)
-- -f
def forward : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, f, a, b, i, j, o => o
  | n + 1, x, p, f, a, b, i, j, o =>
    let i1 : UInt64 := kept 1099511627776 f a b i j
    let j1 : UInt64 := j + (i1 - i)
    let i2 : UInt64 := past 1099511627776 f i1 a
    let j2 : UInt64 := past 1099511627776 f (a + j1) (a + b) - a
    if i1 == i2 && j1 == j2 then o else
    let o := put (spaced x i1 i2 (put o (letter i1 i2 j1 j2))) 10
    let o := if j1 == j2 then o else put (put (bares 1099511627776 x p (a + 1 + j1) (a + 1 + j2) o) 46) 10
    forward n x p f a b i2 j2 o
def optOn (x : List UInt8) (c : UInt64) : UInt64 := if (optOf x 0x6263666575716461 0x4355 c).val == 0 then 0 else 1
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let y := optOf x 0x6263666575716461 0x4355 85
  let ed : UInt64 := optOn x 101
  let fw : UInt64 := optOn x 102
  let r : UInt64 := y.ops
  let z := optOf x 0x6263666575716461 0x4355 67
  let uni : UInt64 := if y.val != 0 then 1 else optOn x 117
  let con : UInt64 := if z.val != 0 then 1 else optOn x 99
  if r == 0 || r == s then put [] 2 else
  if ed + fw == 2 || ed + fw == 1 && (uni == 1 || con == 1) || uni == 1 && con == 1 then put [] 2 else
  let c : UInt64 := if y.val == 0 then 3 else num x y.val
  let d2 : UInt64 := if z.val == 0 then 3 else num x z.val
  let r1 : UInt64 := argEnd (len' x) x r
  if r1 + 1 == s || 1099511627776 < c || 1099511627776 < d2 then put [] 2 else
  let r2 : UInt64 := argEnd (len' x) x (r1 + 1)
  if r2 + 1 != s then put [] 2 else
  let e : UInt64 := s + 4 + size x s
  let p := starts (len' x) x (s + 4) e bnew
  let a : UInt64 := bsize p - 1
  let p := starts (len' x) x (e + 4) (e + 4 + size x e) p
  let b : UInt64 := bsize p - a - 2
  let p := bpush p (optOn x 98)
  let g := slide 1099511627776 x p a b 0 0
  if g == a && g == b then put [] 0 else
  if (optOf x 0x6263666575716461 0x4355 113).val != 0 then
    put (put (say 8 x 0x726566666964 (put (copy (len' x) x (r1 + 1) r2 (say 8 x 0x20646e6120 (copy (len' x) x r r1 (say 8 x 0x2073656c6946 [])))) 32)) 10) 1 else
  let q := rows 1099511627776 x p a b 0 1 0 (bpush bnew (g + 1))
  let d := q.d
  let ok := q.ok
  let o : UInt64 := d * (d + 1) / 2
  let h := furthest 65536 q.t o d 0 0 0
  let i : UInt64 := if ok == 1 then a else h.g - 1
  let j : UInt64 := if ok == 1 then b else i + d - 2 * h.k
  let f := back 1099511627776 q.t a (o - d) d i j (ones 1099511627776 (a + b) bnew)
  if ed == 1 then put (edScript 1099511627776 x p f a b 0 0 []) 1 else
  if fw == 1 then put (forward 1099511627776 x p f a b 0 0 []) 1 else
  if con == 1 then
    let o := put (copy (len' x) x r r1 (say 8 x 0x202a2a2a [])) 10
    let o := put (copy (len' x) x (r1 + 1) r2 (say 8 x 0x202d2d2d o)) 10
    put (context 1099511627776 x p f a b d2 0 0 o) 1 else
  if uni == 0 then put (normal 1099511627776 x p f a b 0 0 []) 1 else
  let o := put (copy (len' x) x r r1 (say 8 x 0x202d2d2d [])) 10
  let o := put (copy (len' x) x (r1 + 1) r2 (say 8 x 0x202b2b2b o)) 10
  put (unified 1099511627776 x p f a b c 0 0 o) 1
