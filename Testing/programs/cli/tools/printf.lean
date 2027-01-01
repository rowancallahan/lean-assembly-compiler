-- printf [--] FORMAT [ARG ..]: POSIX's printf without the floating conversions. %[n$][-+ #0][width][.precision] with s b c d i u o x X, %%, and \a \b \f \n \r \t \v \\ \" \ooo \c.
-- The format is used again as long as there are arguments. A number that is wrong or too large: it is printed as far as it goes, and status 1. A wrong format: status 1 at that place. With status 1 a line on stderr.
-- lib: Text Args Print Num Lit
-- stdin: no
-- args: count
-- status: both
def isDigit (b : UInt64) : UInt64 := if 48 ≤ b && b ≤ 57 then 1 else 0
def oct (b : UInt64) : UInt64 := if 48 ≤ b && b ≤ 55 then 1 else 0
-- what the letter b means after a backslash; 0: nothing
def escape (b : UInt64) : UInt64 :=
  if b == 97 then 7 else if b == 98 then 8 else if b == 102 then 12 else if b == 110 then 10 else if b == 114 then 13 else if b == 116 then 9 else if b == 118 then 11 else if b == 92 then 92 else 0
-- how many digits of an octal number of at most 3 there are at i
def octs (x : List UInt8) (i : UInt64) : UInt64 := if oct (rd x i) == 0 then 0 else if oct (rd x (i + 1)) == 0 then 1 else if oct (rd x (i + 2)) == 0 then 2 else 3
def octValue (x : List UInt8) (i k : UInt64) : UInt64 :=
  let a : UInt64 := rd x i - 48
  if k == 0 then 0 else if k == 1 then a else if k == 2 then a * 8 + (rd x (i + 1) - 48) else ((a * 8 + (rd x (i + 1) - 48)) * 8 + (rd x (i + 2) - 48)) &&& 255
-- the digits from i on: where they end, and their value up to 2^32
def digitsEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if isDigit (rd x i) == 1 then digitsEnd n x (i + 1) else i
def digitsValue : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a =>
    if isDigit (rd x i) == 0 then a else
    let b : UInt64 := a * 10 + (rd x i - 48)
    digitsValue n x (i + 1) (if b < 4294967296 then b else 4294967296)
-- the flags as bits: 1 -, 2 +, 4 blank, 8 #, 16 0
def flagBit (b : UInt64) : UInt64 := if b == 45 then 1 else if b == 43 then 2 else if b == 32 then 4 else if b == 35 then 8 else if b == 48 then 16 else 0
def flagsEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if flagBit (rd x i) != 0 then flagsEnd n x (i + 1) else i
def flagsValue : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if flagBit (rd x i) != 0 then flagsValue n x (i + 1) (a ||| flagBit (rd x i)) else a
-- a piece of the format: k is 0 for the byte c, 1 for a conversion, 2 for \c, 3 for a mistake; to is what follows.
-- f: the flags, w: the width, p: the precision + 1 (0: none), n: the argument by number (0: the next one), c: the letter
structure P where
  k : UInt64
  c : UInt64
  f : UInt64
  w : UInt64
  p : UInt64
  n : UInt64
  to : UInt64
def byteP (c to : UInt64) : P := { k := 0, c := c, f := 0, w := 0, p := 0, n := 0, to := to }
def otherP (k to : UInt64) : P := { k := k, c := 0, f := 0, w := 0, p := 0, n := 0, to := to }
def letterOk (c : UInt64) : UInt64 := if c == 115 || c == 98 || c == 99 || c == 100 || c == 105 || c == 117 || c == 111 || c == 120 || c == 88 then 1 else 0
-- the conversion behind the % whose bytes start at i
def convAt (x : List UInt8) (i : UInt64) : P :=
  if rd x i == 37 then byteP 37 (i + 1) else
  let e : UInt64 := digitsEnd (len' x) x i
  let named : UInt64 := if i < e && rd x e == 36 then 1 else 0
  let n : UInt64 := if named == 1 then digitsValue (len' x) x i 0 else 0
  let j : UInt64 := if named == 1 then e + 1 else i
  let f : UInt64 := flagsValue (len' x) x j 0
  let a : UInt64 := flagsEnd (len' x) x j
  let w : UInt64 := digitsValue (len' x) x a 0
  let b : UInt64 := digitsEnd (len' x) x a
  let dot : UInt64 := if rd x b == 46 then 1 else 0
  let p : UInt64 := if dot == 1 then digitsValue (len' x) x (b + 1) 0 + 1 else 0
  let d : UInt64 := if dot == 1 then digitsEnd (len' x) x (b + 1) else b
  if rd x d == 0 then otherP 3 d else
  if named == 1 && n == 0 || letterOk (rd x d) == 0 || 1000000 < w || 1000001 < p then otherP 3 (d + 1) else
  { k := 1, c := rd x d, f := f, w := w, p := p, n := n, to := d + 1 }
def pieceAt (x : List UInt8) (i : UInt64) : P :=
  if rd x i == 37 then convAt x (i + 1) else
  if rd x i != 92 then byteP (rd x i) (i + 1) else
  let b : UInt64 := rd x (i + 1)
  let k : UInt64 := octs x (i + 1)
  if k != 0 then byteP (octValue x (i + 1) k) (i + 1 + k) else
  if b == 99 then otherP 2 (i + 2) else
  if b == 34 then byteP 34 (i + 2) else
  if escape b != 0 then byteP (escape b) (i + 2) else byteP 92 (i + 1)
-- a text made of the argument of %b; stop is 1 after \c
structure T where
  t : Bytes
  stop : UInt64
def unescaped : Nat → List UInt8 → UInt64 → Bytes → T
  | 0, x, i, t => { t := t, stop := 0 }
  | n + 1, x, i, t =>
    if rd x i == 0 then { t := t, stop := 0 } else
    if rd x i != 92 then unescaped n x (i + 1) (put t (rd x i)) else
    let b : UInt64 := rd x (i + 1)
    if b == 99 then { t := t, stop := 1 } else
    if b == 48 then (let k : UInt64 := octs x (i + 2); unescaped n x (i + 2 + k) (put t (octValue x (i + 2) k))) else
    if oct b == 1 then (let k : UInt64 := octs x (i + 1); unescaped n x (i + 1 + k) (put t (octValue x (i + 1) k))) else
    if escape b != 0 then unescaped n x (i + 2) (put t (escape b)) else unescaped n x (i + 1) (put t 92)
-- a number of an argument: its sign and size; over: the size is 2^64 or more; bad: it was not all a number
structure V where
  neg : UInt64
  v : UInt64
  over : UInt64
  bad : UInt64
def digitValue (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 57 then c - 48 else if 97 ≤ c && c ≤ 102 then c - 87 else if 65 ≤ c && c ≤ 70 then c - 55 else 99
def valueEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, base => i
  | n + 1, x, i, base => if digitValue (rd x i) < base then valueEnd n x (i + 1) base else i
def valueGo : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → V
  | 0, x, i, base, a, over => { neg := 0, v := a, over := over, bad := 0 }
  | n + 1, x, i, base, a, over =>
    let d : UInt64 := digitValue (rd x i)
    if d < base then
      (if (18446744073709551615 - d) / base < a then valueGo n x (i + 1) base a 1 else valueGo n x (i + 1) base (a * base + d) over)
    else { neg := 0, v := a, over := over, bad := 0 }
def blankEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 32 || 9 ≤ rd x i && rd x i ≤ 13 then blankEnd n x (i + 1) else i
-- the argument at a as a C constant; `'c` is the code of c. Nothing (a is behind e) and the empty word are 0
def constant (x : List UInt8) (a e : UInt64) : V :=
  if !(a < e) || rd x a == 0 then { neg := 0, v := 0, over := 0, bad := 0 } else
  if rd x a == 39 || rd x a == 34 then { neg := 0, v := rd x (a + 1), over := 0, bad := if rd x (a + 1) != 0 && rd x (a + 2) == 0 then 0 else 1 } else
  let i : UInt64 := blankEnd (len' x) x a
  let neg : UInt64 := if rd x i == 45 then 1 else 0
  let j : UInt64 := if rd x i == 45 || rd x i == 43 then i + 1 else i
  let hex : UInt64 := if rd x j == 48 && (rd x (j + 1) == 120 || rd x (j + 1) == 88) then 1 else 0
  let base : UInt64 := if hex == 1 then 16 else if rd x j == 48 then 8 else 10
  let s : UInt64 := if hex == 1 then j + 2 else j
  let r := valueGo (len' x) x s base 0 0
  let t : UInt64 := valueEnd (len' x) x s base
  { neg := neg, v := r.v, over := r.over, bad := if s < t && rd x t == 0 then 0 else 1 }
-- the digits of v in base `base`; u is 1 for capitals
def inBase : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, base, u, v, t => t
  | n + 1, x, base, u, v, t =>
    let d : UInt64 := v % base
    put (if v < base then t else inBase n x base u (v / base) t) (if d < 10 then 48 + d else if u == 1 then 55 + d else 87 + d)
def addText : Nat → Bytes → UInt64 → Bytes → Bytes
  | 0, t, i, o => o
  | n + 1, t, i, o => if i < len t then addText n t (i + 1) (put o (rd t i)) else o
-- k times the byte b
def times : Nat → UInt64 → UInt64 → Bytes → Bytes
  | 0, k, b, o => o
  | n + 1, k, b, o => if k == 0 then o else times n (k - 1) b (put o b)
-- what stands in front of the digits: 1 -, 2 +, 3 blank, 4 0x, 5 0X
def addPrefix (q : UInt64) (o : Bytes) : Bytes :=
  if q == 1 then put o 45 else if q == 2 then put o 43 else if q == 3 then put o 32 else if q == 4 then put (put o 48) 120 else if q == 5 then put (put o 48) 88 else o
def prefixLen (q : UInt64) : UInt64 := if q == 0 then 0 else if q ≤ 3 then 1 else 2
-- o, then the prefix q, z zeros and the text t, made w wide: with - in the flags f blanks behind, else with zero = 1 more zeros, else blanks in front
def padded (f w zero q z : UInt64) (t o : Bytes) : Bytes :=
  let n : UInt64 := prefixLen q + z + len t
  let k : UInt64 := if n < w then w - n else 0
  if f &&& 1 != 0 then times 1099511627776 k 32 (addText 1099511627776 t 0 (times 1099511627776 z 48 (addPrefix q o))) else
  if zero == 1 then addText 1099511627776 t 0 (times 1099511627776 (z + k) 48 (addPrefix q o)) else
  addText 1099511627776 t 0 (times 1099511627776 z 48 (addPrefix q (times 1099511627776 k 32 o)))
-- the first p - 1 bytes of the argument at a (all if p is 0)
def cutArg : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, a, e, p, t => t
  | n + 1, x, a, e, p, t => if a < e && rd x a != 0 && p != 1 then cutArg n x (a + 1) e (if p == 0 then 0 else p - 1) (put t (rd x a)) else t
def cutText : Nat → Bytes → UInt64 → UInt64 → Bytes → Bytes
  | 0, s, i, p, t => t
  | n + 1, s, i, p, t => if i < len s && p != 1 then cutText n s (i + 1) (if p == 0 then 0 else p - 1) (put t (rd s i)) else t
-- o: the output; u: how many arguments are used; bad: status 1; stop: nothing more is printed
structure S where
  o : Bytes
  u : UInt64
  bad : UInt64
  stop : UInt64
-- the number conversion g of the value with sign s (1: below 0) and size v
def numberOut (x : List UInt8) (g : P) (s v : UInt64) (o : Bytes) : Bytes :=
  let base : UInt64 := if g.c == 111 then 8 else if g.c == 120 || g.c == 88 then 16 else 10
  let t := inBase 70 x base (if g.c == 88 then 1 else 0) v []
  let t2 := if g.p == 1 && v == 0 then [] else t
  let need : UInt64 := if g.p == 0 then 0 else if len t2 < g.p - 1 then g.p - 1 - len t2 else 0
  let z : UInt64 := if g.c == 111 && g.f &&& 8 != 0 && need == 0 && (len t2 == 0 || rd t2 0 != 48) then 1 else need
  let signed : UInt64 := if g.c == 100 || g.c == 105 then 1 else 0
  let q : UInt64 := if signed == 1 then (if s == 1 then 1 else if g.f &&& 2 != 0 then 2 else if g.f &&& 4 != 0 then 3 else 0) else
    if g.f &&& 8 != 0 && v != 0 && (g.c == 120 || g.c == 88) then (if g.c == 120 then 4 else 5) else 0
  padded g.f g.w (if g.f &&& 16 != 0 && g.p == 0 then 1 else 0) q z t2 o
-- the conversion g of the argument at a (behind e: there is none)
def convert (x : List UInt8) (g : P) (a e : UInt64) (r : S) : S :=
  let u : UInt64 := r.u
  let bad : UInt64 := r.bad
  if g.c == 115 then { o := padded g.f g.w 0 0 0 (cutArg (len' x) x a e g.p []) r.o, u := u, bad := bad, stop := 0 } else
  if g.c == 99 then { o := padded g.f g.w 0 0 0 (put [] (if a < e then rd x a else 0)) r.o, u := u, bad := bad, stop := 0 } else
  if g.c == 98 then
    let y := unescaped (len' x) x (if a < e then a else len x) []
    let s := y.t
    { o := padded g.f g.w 0 0 0 (cutText 1099511627776 s 0 g.p []) r.o, u := u, bad := bad, stop := y.stop }
  else
  let v := constant x a e
  if g.c == 100 || g.c == 105 then
    let limit : UInt64 := if v.neg == 1 then 9223372036854775808 else 9223372036854775807
    let far : UInt64 := if v.over == 1 || limit < v.v then 1 else 0
    let m : UInt64 := if far == 1 then limit else v.v
    { o := numberOut x g (if v.neg == 1 && m != 0 then 1 else 0) m r.o, u := u, bad := if far == 1 then 1 else bad ||| v.bad, stop := 0 }
  else
    let m : UInt64 := if v.over == 1 then 18446744073709551615 else if v.neg == 1 then 0 - v.v else v.v
    { o := numberOut x g 0 m r.o, u := u, bad := if v.over == 1 then 1 else bad ||| v.bad, stop := 0 }
-- the format from i on, once; the arguments that are left start at b and end at e
def once : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → S → S
  | 0, x, i, b, e, r => r
  | n + 1, x, i, b, e, r =>
    if rd x i == 0 then r else
    let g := pieceAt x i
    if g.k == 0 then once n x g.to b e { o := put r.o g.c, u := r.u, bad := r.bad, stop := 0 } else
    if g.k == 2 then { o := r.o, u := r.u, bad := r.bad, stop := 1 } else
    if g.k == 3 then { o := r.o, u := r.u, bad := 1, stop := 1 } else
    let k : UInt64 := if g.n == 0 then r.u else g.n - 1
    let u : UInt64 := if g.n == 0 then r.u + 1 else if r.u < g.n then g.n else r.u
    let s := convert x g (skipArgs 256 x k b) e { o := r.o, u := u, bad := r.bad, stop := 0 }
    if s.stop == 1 then s else once n x g.to b e s
-- the up to 8 characters packed in s, the first one lowest
def say : Nat → List UInt8 → UInt64 → Bytes → Bytes
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else say n x (s >>> 8) (put o (s &&& 255))
-- behind the output: a 0 byte, the line on stderr if something was wrong, and the status
def closing (x : List UInt8) (o : Bytes) (bad : UInt64) : Bytes :=
  let o := put o 0
  if bad == 0 then put o 0 else
  let o := say 8 x 0x203a66746e697270 o
  let o := say 8 x 0x2064696c61766e69 o
  let o := say 8 x 0x746e656d75677261 o
  let o := say 8 x 0x6d726f6620726f20 o
  let o := say 8 x 0xa7461 o
  put o bad
def rounds : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Bytes → UInt64 → Bytes
  | 0, x, f, b, e, o, bad => closing x o bad
  | n + 1, x, f, b, e, o, bad =>
    let r := once (len' x) x f b e { o := o, u := 0, bad := bad, stop := 0 }
    let next : UInt64 := skipArgs 256 x r.u b
    if r.stop == 1 || r.u == 0 || !(next < e) then closing x r.o r.bad else rounds n x f next e r.o r.bad
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let f : UInt64 := if 1 < e && isArg 8 x 1 0x2d2d == 1 then 4 else 1
  if f < e then rounds 300 x f (argEnd (len' x) x f + 1) e [] 0 else closing x [] 1
