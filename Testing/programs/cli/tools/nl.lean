-- nl [-p] [-b a|t|n|pBRE] [-h ..] [-f ..] [-d XY] [-l N] [-n ln|rn|rz] [-w N] [-s TEXT] [-v N] [-i N] < FILE: numbers the
-- lines. A line `\:\:\:`, `\:\:`, `\:` starts a header, body, footer and gives an empty line; a header starts the numbers anew
-- (not with -p). A line without number is written as it is.
-- pBRE: the lines with a piece that fits the basic regular expression.
-- lib: Text Args Opts AllOpts Num Print Lit Class Pat Read
-- stdin: yes
-- args: count
-- status: first
-- g: 0 the width, 1 the step, 2 the first number, 3 -l, 4 the types of header, body and footer (0 no line, 1 lines with text,
-- 2 all, 3 a pattern; in 2 bits each), 5 the format (0 rn, 1 ln, 2 rz), 6 1 with -p, 7 and 8 TEXT (7 is 0 for a tab), 9 and 10 the delimiter
def pair (x : List UInt8) (i : UInt64) (g : Buf) : UInt64 := if rd x i == bget g 9 && rd x (i + 1) == bget g 10 then 1 else 0
-- the line i .. j - 1: 0 header, 1 body, 2 footer, 3 a line of the text
def mark (x : List UInt8) (i j : UInt64) (g : Buf) : UInt64 :=
  if j - i == 2 then (if pair x i g == 1 then 2 else 3)
  else if j - i == 4 then (if pair x i g == 1 && pair x (i + 2) g == 1 then 1 else 3)
  else if j - i == 6 then (if pair x i g == 1 && pair x (i + 2) g == 1 && pair x (i + 4) g == 1 then 0 else 3)
  else 3
-- the number k as -n says it; k from 2^63 on stands for the negative number k - 2^64
def minus (x : List UInt8) (neg : UInt64) (o : List UInt8) : List UInt8 := if neg == 1 then put o 45 else o
def numOut (x : List UInt8) (k : UInt64) (g : Buf) (o : List UInt8) : List UInt8 :=
  let w : UInt64 := bget g 0
  let neg : UInt64 := if 9223372036854775808 ≤ k then 1 else 0
  let a : UInt64 := if neg == 1 then 0 - k else k
  let c : UInt64 := digitCount 20 a + neg
  let z : UInt64 := if c < w then w - c else 0
  if bget g 5 == 0 then dec 20 x a (minus x neg (fill 4096 x z 32 o)) else
  if bget g 5 == 1 then fill 4096 x z 32 (dec 20 x a (minus x neg o)) else dec 20 x a (fill 4096 x z 48 (minus x neg o))
def sep (x : List UInt8) (g : Buf) (o : List UInt8) : List UInt8 :=
  if bget g 7 == 0 then put o 9 else copy (len' x) x (bget g 7) (bget g 8) o
-- c: the section; k: the next number; b: empty lines in a row that have no number yet
-- the patterns of header, body and footer, and 1 if the line i .. j - 1 fits the one of section c (asked only for type 3)
structure Seen where
  u : Buf
  v : Buf
  w : Buf
  ok : UInt64
def look (x : List UInt8) (i j t c : UInt64) (u v w : Buf) : Seen :=
  if t != 3 then { u := u, v := v, w := w, ok := 0 } else
  if c == 0 then
    (let z : UInt64 := bsize u
    let r := search x z i j u
    let k := r.ok
    { u := r.b, v := v, w := w, ok := k })
  else if c == 1 then
    (let z : UInt64 := bsize v
    let r := search x z i j v
    let k := r.ok
    { u := u, v := r.b, w := w, ok := k })
  else
    let z : UInt64 := bsize w
    let r := search x z i j w
    let k := r.ok
    { u := u, v := v, w := r.b, ok := k }
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Buf → List UInt8 → List UInt8
  | 0, x, i, e, c, k, b, g, u, v, w, o => o
  | n + 1, x, i, e, c, k, b, g, u, v, w, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let m : UInt64 := mark x i j g
      if m != 3 then
        go n x (nextLine j e) e m (if m == 0 && bget g 6 == 0 then bget g 2 else k) 0 g u v w (put o 10)
      else
        let t : UInt64 := (bget g 4 >>> (c + c)) &&& 3
        let a : UInt64 := if i < j then 0 else b + 1
        let s := look x i j t c u v w
        let u := s.u
        let v := s.v
        let w := s.w
        if t == 2 && (i < j || bget g 3 ≤ a) || t == 1 && i < j || s.ok == 1 then
          go n x (nextLine j e) e c (k + bget g 1) 0 g u v w (put (copy (len' x) x i j (sep x g (numOut x k g o))) 10)
        else go n x (nextLine j e) e c k a g u v w (put (copy (len' x) x i j o) 10)
    else o
-- where the value of the last option c is (r: none so far); a holds all options from the k-th number on
def placeOf : Nat → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, c, k, r, a => r
  | n + 1, c, k, r, a => if k < bsize a then placeOf n c (k + 2) (if bget a k == c then bget a (k + 1) else r) a else r
def value (x : List UInt8) (q d : UInt64) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) q 0 0 a
  if p == 0 then d else num x p
-- which lines: 3 a pattern, 4 if it is not a, t, n or p..
def style (x : List UInt8) (q d : UInt64) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) q 0 0 a
  if p == 0 then d else if rd x p == 112 then 3 else if rd x p == 0 || rd x (p + 1) != 0 then 4 else if rd x p == 97 then 2 else if rd x p == 116 then 1 else if rd x p == 110 then 0 else 4
-- the basic regular expression in the argument at p, as one more choice behind b; empty if it is wrong
def readStyle1 (x : List UInt8) (k f p : UInt64) (b : Buf) : Buf :=
  let h : UInt64 := bsize b
  let r := reads (len' x) x k 0 f 65536 0 2 (h + 1) (h + 2) p (argEnd (len' x) x p) (bpush (bpush (bpush b 7) 6) 6)
  let j := r.i
  if j == 0 then bnew else orElse h r.b
-- the pattern behind the p of the value of the option q; empty if the value is no p.. or the pattern is wrong
def pattern (x : List UInt8) (q : UInt64) (a : Buf) : Buf :=
  let p : UInt64 := placeOf (len' x) q 0 0 a
  if p == 0 then bnew else if rd x p != 112 then bnew else readStyle1 x 0 0 (p + 1) (bpush bnew 7)
-- 1 if a pattern is asked for and is wrong or takes too much room
def wrong (t : UInt64) (p : Buf) : UInt64 := if t == 3 && (bsize p == 0 || 65536 < bsize p + 4) then 1 else 0
-- -n: 3 if it is not rn, ln or rz
def format (x : List UInt8) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) 110 0 0 a
  if p == 0 then 0 else if rd x p == 0 || rd x (p + 1) == 0 || rd x (p + 2) != 0 then 3
  else if rd x p == 114 && rd x (p + 1) == 110 then 0 else if rd x p == 108 && rd x (p + 1) == 110 then 1 else if rd x p == 114 && rd x (p + 1) == 122 then 2 else 3
-- -d: the first character and, 256 times, the second; 0 if it is not one or two characters
def delim (x : List UInt8) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) 100 0 0 a
  if p == 0 then 92 + 256 * 58 else if rd x p == 0 then 0 else if rd x (p + 1) == 0 then rd x p + 256 * 58
  else if rd x (p + 2) == 0 then rd x p + 256 * rd x (p + 1) else 0
-- the options: -p has no value, -b -h -f -d -l -n -w -s -v -i have one
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let y := getAll (len' x) x 1 e 0x1000000000000 0xc8535400000000 0 bnew
  if y.ops != e then put [] 1 else
  let a := y.b
  let th : UInt64 := style x 104 0 a
  let tb : UInt64 := style x 98 1 a
  let tf : UInt64 := style x 102 0 a
  let w : UInt64 := value x 119 6 a
  let vp : UInt64 := placeOf (len' x) 118 0 0 a
  let vn : UInt64 := if vp == 0 then 0 else if rd x vp == 45 then 1 else 0
  let v : UInt64 := if vn == 1 then num x (vp + 1) else value x 118 1 a
  let s0 : UInt64 := if vn == 1 then 0 - v else v
  let d : UInt64 := value x 105 1 a
  let l : UInt64 := value x 108 1 a
  let f : UInt64 := format x a
  let q : UInt64 := delim x a
  if th == 4 || tb == 4 || tf == 4 || f == 3 || q == 0 || w == 0 || 4096 < w || 1099511627776 < v || 1073741824 < d || l == 0 || 1073741824 < l then put [] 1 else
  let u := pattern x 104 a
  let y1 := pattern x 98 a
  let z := pattern x 102 a
  if wrong th u == 1 || wrong tb y1 == 1 || wrong tf z == 1 then put [] 1 else
  let s : UInt64 := placeOf (len' x) 115 0 0 a
  let p : UInt64 := flagIn (len' x) 112 0 a
  let g := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) d) s0) l) (th + 4 * tb + 16 * tf)) f) p) s) (argEnd (len' x) x s)) (q &&& 255)) (q >>> 8)
  go (len' x) x e (len x) 1 s0 0 g u y1 z (put [] 0)
