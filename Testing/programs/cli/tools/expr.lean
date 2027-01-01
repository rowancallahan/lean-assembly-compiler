-- expr [--] ARG ..: an expression of POSIX. From the weakest binding: | & (= != < <= > >=) (+ -) (* / %) :, all left to right, and ( ).
-- s : p matches the basic regular expression p at the start of s: the number of bytes matched (0: no match), or with \( \) what the first
-- group matched (empty: no match). A wrong or too large pattern, a pattern that is a computed number, and \( \) on a number that was computed: status 2.
-- Numbers are an optional `-` and digits, from -2^63 to 2^63 - 1; a result outside: status 3. A wrong expression or a division by 0: status 2.
-- lib: Text Args Print Num Lit Class Pat First Groups Read
-- stdin: no
-- args: count
-- status: first
-- a value or an end: k is 0 for the word at v, 1 for the number v (below 0 from 2^63 on), 2 for the bytes v / 2^32 .. v % 2^32 - 1 of the input; i is where the next word starts; st is the status, 0 while all is well
structure R where
  k : UInt64
  v : UInt64
  i : UInt64
  st : UInt64
def stop (s : UInt64) : R := { k := 0, v := 0, i := 0, st := s }
def count (v i : UInt64) : R := { k := 1, v := v, i := i, st := 0 }
def skip (x : List UInt8) (p : UInt64) : UInt64 := argEnd (len' x) x p + 1
def isNeg (a : UInt64) : UInt64 := if a < 9223372036854775808 then 0 else 1
-- the digits from i on as a number up to 2^63; 2^64 - 1: no digits only; 2^64 - 2: too large
def magnitude : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a =>
    let c : UInt64 := rd x i
    if c == 0 then a else if c < 48 || 57 < c then 18446744073709551615 else
    let d : UInt64 := c - 48
    magnitude n x (i + 1) (if 922337203685477580 < a then 18446744073709551614 else if 9223372036854775808 < a * 10 + d then 18446744073709551614 else a * 10 + d)
-- f: 0 no number, 1 the number v, 2 a number that is too large
structure N where
  f : UInt64
  v : UInt64
def asNumber (x : List UInt8) (k v : UInt64) : N :=
  if k == 1 then { f := 1, v := v } else
  let s : UInt64 := if rd x v == 45 then 1 else 0
  let q : UInt64 := v + s
  if rd x q == 0 then { f := 0, v := 0 } else
  let m : UInt64 := magnitude (len' x) x q 0
  if m == 18446744073709551615 then { f := 0, v := 0 } else
  if s == 1 then (if m ≤ 9223372036854775808 then { f := 1, v := 0 - m } else { f := 2, v := 0 }) else
  if m < 9223372036854775808 then { f := 1, v := m } else { f := 2, v := 0 }
def numText (x : List UInt8) (v : UInt64) : List UInt8 :=
  if isNeg v == 1 then dec 20 x (0 - v) (put [] 45) else dec 20 x v []
def textOf (x : List UInt8) (k v : UInt64) : Bytes :=
  if k == 0 then copy (len' x) x v (argEnd (len' x) x v) [] else
  if k == 2 then copy (len' x) x (v / 4294967296) (v % 4294967296) [] else numText x v
-- the number that a built text t says: as `magnitude` and `asNumber` say it of the input
def magnitudeB : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, i, a => a
  | n + 1, t, i, a =>
    let c : UInt64 := rd t i
    if c == 0 then a else if c < 48 || 57 < c then 18446744073709551615 else
    let d : UInt64 := c - 48
    magnitudeB n t (i + 1) (if 922337203685477580 < a then 18446744073709551614 else if 9223372036854775808 < a * 10 + d then 18446744073709551614 else a * 10 + d)
def asText (t : Bytes) : N :=
  let s : UInt64 := if rd t 0 == 45 then 1 else 0
  if rd t s == 0 then { f := 0, v := 0 } else
  let m : UInt64 := magnitudeB (len' t) t s 0
  if m == 18446744073709551615 then { f := 0, v := 0 } else
  if s == 1 then (if m ≤ 9223372036854775808 then { f := 1, v := 0 - m } else { f := 2, v := 0 }) else
  if m < 9223372036854775808 then { f := 1, v := m } else { f := 2, v := 0 }
def numberOf (x : List UInt8) (k v : UInt64) : N :=
  if k == 2 then asText (textOf x k v) else asNumber x k v
-- 1 for the empty word and for 0
def null (x : List UInt8) (k v : UInt64) : UInt64 :=
  let a := numberOf x k v
  if k == 0 && rd x v == 0 then 1 else if k == 2 && v / 4294967296 == v % 4294967296 then 1 else if a.f == 1 && a.v == 0 then 1 else 0
-- two built texts in the order of their bytes: 0 before, 1 equal, 2 after
def cmpText : Nat → Bytes → Bytes → UInt64 → UInt64
  | 0, a, b, i => 1
  | n + 1, a, b, i =>
    if i < len a && i < len b then (if rd a i < rd b i then 0 else if rd b i < rd a i then 2 else cmpText n a b (i + 1)) else
    if i < len a then 2 else if i < len b then 0 else 1
-- the sign of an operator: 1 |, 2 &, 3 <, 4 =, 5 <=, 6 >, 7 !=, 8 >=, 9 +, 10 -, 11 *, 12 /, 13 %; 0: none
def opAt (x : List UInt8) (p : UInt64) : UInt64 :=
  if isArg 8 x p 0x7c == 1 then 1 else if isArg 8 x p 0x26 == 1 then 2 else if isArg 8 x p 0x3c == 1 then 3 else
  if isArg 8 x p 0x3d == 1 then 4 else if isArg 8 x p 0x3d3c == 1 then 5 else if isArg 8 x p 0x3e == 1 then 6 else
  if isArg 8 x p 0x3d21 == 1 then 7 else if isArg 8 x p 0x3d3e == 1 then 8 else if isArg 8 x p 0x2b == 1 then 9 else
  if isArg 8 x p 0x2d == 1 then 10 else if isArg 8 x p 0x2a == 1 then 11 else if isArg 8 x p 0x2f == 1 then 12 else
  if isArg 8 x p 0x25 == 1 then 13 else if isArg 8 x p 0x3a == 1 then 14 else 0
-- how strongly it binds, from 0 on; 9: no operator
def levelOf (o : UInt64) : UInt64 :=
  if o == 0 then 9 else if o == 1 then 0 else if o == 2 then 1 else if o ≤ 8 then 2 else if o ≤ 10 then 3 else if o ≤ 13 then 4 else 5
def compareOp (x : List UInt8) (o k v j w i : UInt64) : R :=
  let a := numberOf x k v
  let b := numberOf x j w
  let s := textOf x k v
  let t := textOf x j w
  let c : UInt64 := if a.f == 0 || b.f == 0 then cmpText 1099511627776 s t 0 else
    if a.v == b.v then 1 else if a.v + 9223372036854775808 < b.v + 9223372036854775808 then 0 else 2
  if a.f != 0 && b.f != 0 && (a.f == 2 || b.f == 2) then stop 3 else
  let m : UInt64 := if o == 3 then 1 else if o == 4 then 2 else if o == 5 then 3 else if o == 6 then 4 else if o == 7 then 5 else 6
  count ((m >>> c) &&& 1) i
def product (a b i : UInt64) : R :=
  let m : UInt64 := if isNeg a == 1 then 0 - a else a
  let n : UInt64 := if isNeg b == 1 then 0 - b else b
  let s : UInt64 := if isNeg a == isNeg b then 0 else 1
  let l : UInt64 := if s == 1 then 9223372036854775808 else 9223372036854775807
  if m == 0 then count 0 i else if l / m < n then stop 3 else count (if s == 1 then 0 - m * n else m * n) i
-- o is 12 for /, 13 for %
def divide (o a b i : UInt64) : R :=
  if b == 0 then stop 2 else
  let m : UInt64 := if isNeg a == 1 then 0 - a else a
  let n : UInt64 := if isNeg b == 1 then 0 - b else b
  let q : UInt64 := m / n
  if o == 13 then count (if isNeg a == 1 then 0 - (m % n) else m % n) i else
  if isNeg a != isNeg b then count (0 - q) i else if q == 9223372036854775808 then stop 3 else count q i
def math (x : List UInt8) (o k v j w i : UInt64) : R :=
  let a := numberOf x k v
  let b := numberOf x j w
  if a.f == 0 || b.f == 0 then stop 2 else if a.f == 2 || b.f == 2 then stop 3 else
  if o == 9 then (let s : UInt64 := a.v + b.v; if isNeg a.v == isNeg b.v && isNeg s != isNeg a.v then stop 3 else count s i) else
  if o == 10 then (let s : UInt64 := a.v - b.v; if isNeg a.v != isNeg b.v && isNeg s != isNeg a.v then stop 3 else count s i) else
  if o == 11 then product a.v b.v i else divide o a.v b.v i
-- the bytes of t from i on
def bytesOf : Nat → Bytes → UInt64 → Buf → Buf
  | 0, t, i, b => b
  | n + 1, t, i, b => if i < len t then bytesOf n t (i + 1) (bpush b (rd t i)) else b
-- the bytes of the value k v, as numbers
def subject (x : List UInt8) (k v : UInt64) : Buf :=
  let s := textOf x k v
  bytesOf 1099511627776 s 0 bnew
-- the value k v : the value j w
def colon (x : List UInt8) (k v j w i : UInt64) : R :=
  if j == 1 then stop 2 else
  let p : UInt64 := if j == 0 then w else w / 4294967296
  let q : UInt64 := if j == 0 then argEnd (len' x) x w else w % 4294967296
  let r := reads (len' x) x 0 1 0 65536 0 2 1 2 p q (bpush (bpush (bpush bnew 7) 6) 6)
  if r.i == 0 then stop 2 else
  let z : UInt64 := bsize r.b
  if 65536 < z + 4 then stop 2 else
  let g : UInt64 := markOf 10 r.b z 1 1099511627776
  if g != 0 && k == 1 then stop 2 else
  let sb := subject x k v
  let e : UInt64 := bsize sb
  let f := first sb z 0 0 e (dup 65536 0 z r.b)
  let hit : UInt64 := if f.k == e + 1 then 1 else 0
  let y : UInt64 := f.t
  if g == 0 then count (if hit == 1 then y else 0) i else
  let c : UInt64 := if k == 0 then v else v / 4294967296
  if hit == 0 then { k := 2, v := c * 4294967296 + c, i := i, st := 0 } else
  let m := group sb e (bsize f.b / 2) z 1 0 y f.b
  { k := 2, v := (c + m.p) * 4294967296 + (c + m.q), i := i, st := 0 }
-- the operator o between the value k v and the value j w; i: behind the second one
def apply (x : List UInt8) (o k v j w i : UInt64) : R :=
  if o == 1 then (if null x k v == 0 then { k := k, v := v, i := i, st := 0 } else if null x j w == 0 then { k := j, v := w, i := i, st := 0 } else count 0 i) else
  if o == 2 then (if null x k v == 0 && null x j w == 0 then { k := k, v := v, i := i, st := 0 } else count 0 i) else
  if o ≤ 8 then compareOp x o k v j w i else if o == 14 then colon x k v j w i else math x o k v j w i
-- 1 if the operator o with the value k v before it does not look at the value behind it: | behind something, & behind nothing
def decided (x : List UInt8) (o k v : UInt64) : UInt64 := if o == 1 && null x k v == 0 || o == 2 && null x k v == 1 then 1 else 0
-- q is 1 where the value is not looked at: there no operation fails.
-- g below 6: an expression of level g at the word i; 6: a word or ( expression ); from 10 on: operators of level g - 10 behind the value k v, i behind it
def eval : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → R
  | 0, x, e, q, g, k, v, i => stop 2
  | n + 1, x, e, q, g, k, v, i =>
    if g == 6 then
      (if !(i < e) then stop 2 else
      if isArg 8 x i 0x28 == 1 then
        let r := eval n x e q 0 0 0 (i + 2)
        if r.st != 0 then r else if r.i < e && isArg 8 x r.i 0x29 == 1 then { k := r.k, v := r.v, i := r.i + 2, st := 0 } else stop 2
      else if isArg 8 x i 0x29 == 1 || isArg 8 x i 0x2b == 1 then stop 2 else { k := 0, v := i, i := skip x i, st := 0 })
    else if g < 6 then
      let r := eval n x e q (g + 1) 0 0 i
      if r.st != 0 then r else eval n x e q (g + 10) r.k r.v r.i
    else
      let o : UInt64 := if i < e then opAt x i else 0
      if levelOf o != g - 10 then { k := k, v := v, i := i, st := 0 } else
      let d : UInt64 := if q == 1 then 1 else decided x o k v
      let r := eval n x e d (g - 9) 0 0 (skip x i)
      if r.st != 0 then r else
      let s := if q == 1 then count 0 r.i else apply x o k v r.k r.v r.i
      if s.st != 0 then s else eval n x e q g s.k s.v s.i
def answer (x : List UInt8) (r : R) : List UInt8 :=
  let o := put [] (null x r.k r.v)
  put (if r.k == 2 then copy (len' x) x (r.v / 4294967296) (r.v % 4294967296) o else
    if r.k == 0 then copy (len' x) x r.v (argEnd (len' x) x r.v) o else if isNeg r.v == 1 then dec 20 x (0 - r.v) (put o 45) else dec 20 x r.v o) 10
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let f : UInt64 := if 1 < e && isArg 8 x 1 0x2d2d == 1 then 4 else 1
  let r := eval 1099511627776 x e 0 0 0 0 f
  if r.st != 0 then put [] r.st else if r.i < e then put [] 2 else answer x r
