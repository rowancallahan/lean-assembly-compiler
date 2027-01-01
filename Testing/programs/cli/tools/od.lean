-- od [-v] [-A d|o|x|n] [-j SKIP] [-N COUNT] [-t TYPES].. [-bcdosx] < FILE: 16 bytes to a block, one line for each type, the place
-- in front of the first. TYPES: a c and d o u x with a size 1 2 4 8 C S I L (none: 4); no f. SKIP, COUNT: decimal, 0x.., 0.., with
-- b k m behind. `*` for more blocks like the one before. The columns of the lines of a block end together, as in GNU od.
-- lib: Text Args AllOpts Print Same
-- stdin: yes
-- args: count
-- status: first
-- k in base b, with zeros in front until it is w wide
def based : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, w, k, o => o
  | n + 1, x, b, w, k, o =>
    if w == 0 && k == 0 then o else put (based n x b (if w == 0 then 0 else w - 1) (k / b) o) (if k % b < 10 then 48 + k % b else 87 + k % b)
-- the letter of a byte after a backslash, or 0
def letter (b : UInt64) : UInt64 :=
  if b == 0 then 48 else if b == 7 then 97 else if b == 8 then 98 else if b == 9 then 116 else if b == 10 then 110 else if b == 11 then 118 else if b == 12 then 102 else if b == 13 then 114 else 0
def char (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 :=
  if letter b != 0 then put (put (put o 32) 92) (letter b) else if 32 ≤ b && b < 127 then put (put (put o 32) 32) b else based 32 x 8 3 b o
-- the three bytes of the name of the 7 bits c
def nameOf (c : UInt64) : UInt64 :=
  if c == 0 then 0x6c756e else if c == 1 then 0x686f73 else if c == 2 then 0x787473 else if c == 3 then 0x787465 else if c == 4 then 0x746f65 else if c == 5 then 0x716e65 else if c == 6 then 0x6b6361 else if c == 7 then 0x6c6562 else if c == 8 then 0x736220 else if c == 9 then 0x746820 else if c == 10 then 0x6c6e20 else if c == 11 then 0x747620 else if c == 12 then 0x666620 else if c == 13 then 0x726320 else if c == 14 then 0x6f7320 else if c == 15 then 0x697320 else if c == 16 then 0x656c64 else if c == 17 then 0x316364 else if c == 18 then 0x326364 else if c == 19 then 0x336364 else if c == 20 then 0x346364 else if c == 21 then 0x6b616e else if c == 22 then 0x6e7973 else if c == 23 then 0x627465 else if c == 24 then 0x6e6163 else if c == 25 then 0x6d6520 else if c == 26 then 0x627573 else if c == 27 then 0x637365 else if c == 28 then 0x736620 else if c == 29 then 0x736720 else if c == 30 then 0x737220 else if c == 31 then 0x737520 else if c == 32 then 0x707320 else if c == 127 then 0x6c6564 else (c <<< 16) ||| 8224
def named (b : UInt64) (o : Bytes) : List UInt8 :=
  let w : UInt64 := nameOf (b &&& 127)
  put (put (put o (w &&& 255)) ((w >>> 8) &&& 255)) (w >>> 16)
-- a type is 16 * kind + size; kinds: 1 o, 2 d, 3 u, 4 x, 5 c, 6 a; 0 is wrong
def width (k s : UInt64) : UInt64 :=
  if k == 5 || k == 6 then 3 else if k == 4 then s * 2 else
  if k == 1 then (if s == 1 then 3 else if s == 2 then 6 else if s == 4 then 11 else 22) else
  if k == 3 then (if s == 1 then 3 else if s == 2 then 5 else if s == 4 then 10 else 20) else
  if s == 1 then 4 else if s == 2 then 6 else if s == 4 then 11 else 20
def kindOf (c : UInt64) : UInt64 := if c == 111 then 1 else if c == 100 then 2 else if c == 117 then 3 else if c == 120 then 4 else 0
def bytesOf (c : UInt64) : UInt64 := if c == 49 || c == 67 then 1 else if c == 50 || c == 83 then 2 else if c == 52 || c == 73 then 4 else if c == 56 || c == 76 then 8 else 0
-- append the types in the text at i
def types : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, t => t
  | n + 1, x, i, t =>
    let c : UInt64 := rd x i
    if c == 0 then t else
    if c == 99 then types n x (i + 1) (bpush t 81) else
    if c == 97 then types n x (i + 1) (bpush t 97) else
    let k : UInt64 := kindOf c
    if k == 0 then bpush t 0 else
    let s : UInt64 := bytesOf (rd x (i + 1))
    if s == 0 then types n x (i + 1) (bpush t (k * 16 + 4)) else types n x (i + 2) (bpush t (k * 16 + s))
-- the type that -b -c -d -o -s -x stand for, 0 for another option
def shortCode (c : UInt64) : UInt64 := if c == 98 then 17 else if c == 99 then 81 else if c == 100 then 50 else if c == 111 then 18 else if c == 115 then 34 else if c == 120 then 66 else 0
-- the types of all options, in their order
def walk : Nat → List UInt8 → Buf → UInt64 → Buf → Buf
  | 0, x, g, q, t => t
  | n + 1, x, g, q, t =>
    if q < bsize g then
      let c : UInt64 := bget g q
      if c == 116 then
        let p : UInt64 := bget g (q + 1)
        walk n x g (q + 2) (types (len' x) x p t)
      else
        let s : UInt64 := shortCode c
        if s == 0 then walk n x g (q + 2) t else walk n x g (q + 2) (bpush t s)
    else t
-- where the value of the last option c is, or r
def lastOf : Nat → List UInt8 → UInt64 → Buf → UInt64 → UInt64 → UInt64
  | 0, x, c, g, q, r => r
  | n + 1, x, c, g, q, r => if q < bsize g then lastOf n x c g (q + 2) (if bget g q == c then bget g (q + 1) else r) else r
def anyWrong : Nat → List UInt8 → Buf → UInt64 → UInt64
  | 0, x, t, q => 0
  | n + 1, x, t, q => if q < bsize t then (if bget t q == 0 then 1 else anyWrong n x t (q + 1)) else 0
def digit (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 57 then c - 48 else if 97 ≤ c && c ≤ 102 then c - 87 else if 65 ≤ c && c ≤ 70 then c - 55 else 99
structure Parsed where
  v : UInt64
  to : UInt64
-- the digits to base b at i; more than 2^40 stays 2^40
def digitsAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Parsed
  | 0, x, b, i, w => { v := w, to := i }
  | n + 1, x, b, i, w =>
    if digit (rd x i) < b then
      let u : UInt64 := w * b + digit (rd x i)
      digitsAt n x b (i + 1) (if 1099511627776 < u then 1099511627776 else u)
    else { v := w, to := i }
def unitOf (c : UInt64) : UInt64 := if c == 98 then 512 else if c == 107 then 1024 else if c == 109 then 1048576 else 0
-- SKIP or COUNT at p; 2^63 if it is wrong
def numberAt (x : List UInt8) (p : UInt64) : UInt64 :=
  let hex : UInt64 := if rd x p == 48 && (rd x (p + 1) == 120 || rd x (p + 1) == 88) then 1 else 0
  let b : UInt64 := if hex == 1 then 16 else if rd x p == 48 then 8 else 10
  let i : UInt64 := if hex == 1 then p + 2 else p
  let d := digitsAt (len' x) x b i 0
  if d.to == i then 9223372036854775808 else
  let s : UInt64 := rd x d.to
  if s == 0 then d.v else
  if unitOf s == 0 || rd x (d.to + 1) != 0 then 9223372036854775808 else d.v * unitOf s
-- the bytes i .. j - 1, at most n of them, the first one lowest
def load : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 0
  | n + 1, x, i, j => if i < j then rd x i + 256 * load n x (i + 1) j else 0
-- d: the number of s bytes with a sign, w wide
def signed (x : List UInt8) (s w k : UInt64) (o : List UInt8) : List UInt8 :=
  if (k >>> (s * 8 - 1)) &&& (1 : UInt64) == 0 then decPad x k w o else
  let u : UInt64 := if s == 8 then 0 - k else ((1 : UInt64) <<< (s * 8)) - k
  let c : UInt64 := digitCount 20 u + 1
  dec 20 x u (put (if c < w then fill 64 x (w - c) 32 o else o) 45)
def cell (x : List UInt8) (k s w v : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 1 then based 64 x 8 w v o else if k == 4 then based 64 x 16 w v o else if k == 3 then decPad x v w o else
  if k == 2 then signed x s w v o else if k == 5 then char x v o else named v o
-- the fields of one line: f fit into a block, q of them are left; pad spaces are shared among the f
def fields : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, i, j, f, q, pad, o => o
  | n + 1, x, c, i, j, f, q, pad, o =>
    if i < j then
      let s : UInt64 := c % 16
      let w : UInt64 := width (c / 16) s
      let o1 := fill 512 x (pad * q / f - pad * (q - 1) / f + 1) 32 o
      let o2 := cell x (c / 16) s w (load 8 x i (if i + s < j then i + s else j)) o1
      fields n x c (i + s) j f (q - 1) pad o2
    else o
def lineWidth (c : UInt64) : UInt64 := 16 / (c % 16) * (width (c / 16) (c % 16) + 1)
def widest : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64
  | 0, x, t, q, r => r
  | n + 1, x, t, q, r => if q < bsize t then widest n x t (q + 1) (if r < lineWidth (bget t q) then lineWidth (bget t q) else r) else r
-- the place p; a is the letter of the base, d o x n
def place (x : List UInt8) (a p : UInt64) (o : List UInt8) : List UInt8 :=
  if a == 110 then o else if a == 100 then based 32 x 10 7 p o else if a == 120 then based 32 x 16 6 p o else based 32 x 8 7 p o
def blank (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 :=
  if a == 110 then o else fill 8 x (if a == 120 then 6 else 7) 32 o
-- one line for each type, from the q-th on, for the block i .. j - 1
def lineRows : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, q, i, j, b, a, p, o => o
  | n + 1, x, t, q, i, j, b, a, p, o =>
    if q < bsize t then
      let c : UInt64 := bget t q
      let f : UInt64 := 16 / (c % 16)
      let o1 := if q == 0 then place x a p o else blank x a o
      let o2 := fields 16 x c i j f f (b - lineWidth c) o1
      lineRows n x t (q + 1) i j b a p (put o2 10)
    else o
-- d: where the input starts, h: where the first block does; s is 1 after a `*`; all is 1 for -v
def go : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, w, a, all, d, h, i, e, s, o => o
  | n + 1, x, t, w, a, all, d, h, i, e, s, o =>
    if !(i < e) then (if a == 110 then o else put (place x a (i - d) o) 10) else
    let j : UInt64 := if e - i < 16 then e else i + 16
    let q : UInt64 := if all == 1 || i == h || e - i < 16 then 0 else same 16 x (i - 16) i i j
    if q == 0 then go n x t w a all d h j e 0 (lineRows (len' x) x t 0 i j w a (i - d) o) else
    go n x t w a all d h j e 1 (if s == 1 then o else put (put o 42) 10)
def whole (x : List UInt8) (t : Buf) (a all d h e : UInt64) : List UInt8 :=
  go (len' x) x t (widest (len' x) x t 0 0) a all d h h e 0 (put [] 0)
def m (x : List UInt8) : List UInt8 :=
  let d : UInt64 := argsEnd x
  let g := getAll (len' x) x 1 d 0x148801c00000000 0x10040000004002 0 bnew
  if g.ops != d then put [] 1 else
  let t0 := walk (len' x) x g.b 0 bnew
  let t := if bsize t0 == 0 then bpush t0 18 else t0
  let p : UInt64 := lastOf (len' x) x 65 g.b 0 0
  let a : UInt64 := if p == 0 then 111 else if rd x (p + 1) != 0 then 0 else rd x p
  let pj : UInt64 := lastOf (len' x) x 106 g.b 0 0
  let pn : UInt64 := lastOf (len' x) x 78 g.b 0 0
  let skip : UInt64 := if pj == 0 then 0 else numberAt x pj
  let most : UInt64 := if pn == 0 then 4611686018427387904 else numberAt x pn
  if anyWrong (len' x) x t 0 == 1 || a != 100 && a != 111 && a != 120 && a != 110 || len x - d < skip || most == 9223372036854775808 then put [] 1 else
  let h : UInt64 := d + skip
  whole x t a (if flagIn (len' x) 118 0 g.b == 0 then 0 else 1) d h (if most < len x - h then h + most else len x)
