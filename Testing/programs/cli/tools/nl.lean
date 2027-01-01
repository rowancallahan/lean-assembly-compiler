-- nl [-p] [-b a|t|n] [-h a|t|n] [-f a|t|n] [-d XY] [-l N] [-n ln|rn|rz] [-w N] [-s TEXT] [-v N] [-i N] < FILE: numbers the
-- lines. A line `\:\:\:`, `\:\:`, `\:` starts a header, body, footer and gives an empty line; a header starts the numbers anew
-- (not with -p). A line without number is written as it is. No -b p (a pattern).
-- lib: Text Args Opts AllOpts Num Print
-- stdin: yes
-- args: count
-- status: first
-- g: 0 the width, 1 the step, 2 the first number, 3 -l, 4 the types of header, body and footer (0 no line, 1 lines with text,
-- 2 all; in 2 bits each), 5 the format (0 rn, 1 ln, 2 rz), 6 1 with -p, 7 and 8 TEXT (7 is 0 for a tab), 9 and 10 the delimiter
def pair (x : List UInt8) (i : UInt64) (g : Buf) : UInt64 := if rd x i == bget g 9 && rd x (i + 1) == bget g 10 then 1 else 0
-- the line i .. j - 1: 0 header, 1 body, 2 footer, 3 a line of the text
def mark (x : List UInt8) (i j : UInt64) (g : Buf) : UInt64 :=
  if j - i == 2 then (if pair x i g == 1 then 2 else 3)
  else if j - i == 4 then (if pair x i g == 1 && pair x (i + 2) g == 1 then 1 else 3)
  else if j - i == 6 then (if pair x i g == 1 && pair x (i + 2) g == 1 && pair x (i + 4) g == 1 then 0 else 3)
  else 3
def numOut (x : List UInt8) (k : UInt64) (g : Buf) (o : List UInt8) : List UInt8 :=
  let w : UInt64 := bget g 0
  if bget g 5 == 0 then decPad x k w o else
  let c : UInt64 := digitCount 20 k
  let z : UInt64 := if c < w then w - c else 0
  if bget g 5 == 1 then fill 4096 x z 32 (dec 20 x k o) else dec 20 x k (fill 4096 x z 48 o)
def sep (x : List UInt8) (g : Buf) (o : List UInt8) : List UInt8 :=
  if bget g 7 == 0 then put o 9 else copy (len' x) x (bget g 7) (bget g 8) o
-- c: the section; k: the next number; b: empty lines in a row that have no number yet
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, i, e, c, k, b, g, o => o
  | n + 1, x, i, e, c, k, b, g, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let m : UInt64 := mark x i j g
      if m != 3 then
        go n x (nextLine j e) e m (if m == 0 && bget g 6 == 0 then bget g 2 else k) 0 g (put o 10)
      else
        let t : UInt64 := (bget g 4 >>> (c + c)) &&& 3
        let a : UInt64 := if i < j then 0 else b + 1
        if t == 2 && (i < j || bget g 3 ≤ a) || t == 1 && i < j then
          go n x (nextLine j e) e c (k + bget g 1) 0 g (put (copy (len' x) x i j (sep x g (numOut x k g o))) 10)
        else go n x (nextLine j e) e c k a g (put (copy (len' x) x i j o) 10)
    else o
-- where the value of the last option c is (r: none so far); a holds all options from the k-th number on
def placeOf : Nat → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, c, k, r, a => r
  | n + 1, c, k, r, a => if k < bsize a then placeOf n c (k + 2) (if bget a k == c then bget a (k + 1) else r) a else r
def value (x : List UInt8) (q d : UInt64) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) q 0 0 a
  if p == 0 then d else num x p
-- which lines: 3 if it is not a, t or n
def style (x : List UInt8) (q d : UInt64) (a : Buf) : UInt64 :=
  let p : UInt64 := placeOf (len' x) q 0 0 a
  if p == 0 then d else if rd x p == 0 || rd x (p + 1) != 0 then 3 else if rd x p == 97 then 2 else if rd x p == 116 then 1 else if rd x p == 110 then 0 else 3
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
  let v : UInt64 := value x 118 1 a
  let d : UInt64 := value x 105 1 a
  let l : UInt64 := value x 108 1 a
  let f : UInt64 := format x a
  let q : UInt64 := delim x a
  if th == 3 || tb == 3 || tf == 3 || f == 3 || q == 0 || w == 0 || 4096 < w || 1099511627776 < v || 1073741824 < d || l == 0 || 1073741824 < l then put [] 1 else
  let s : UInt64 := placeOf (len' x) 115 0 0 a
  let p : UInt64 := flagIn (len' x) 112 0 a
  let g := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) d) v) l) (th + 4 * tb + 16 * tf)) f) p) s) (argEnd (len' x) x s)) (q &&& 255)) (q >>> 8)
  go (len' x) x e (len x) 1 v 0 g (put [] 0)
