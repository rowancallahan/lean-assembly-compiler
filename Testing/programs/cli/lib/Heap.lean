-- texts in a buffer of fixed size, one byte in each number
-- the text p .. e - 1 once more at t
def again : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, p, e, t, h => h
  | n + 1, p, e, t, h => if p < e then again n (p + 1) e (t + 1) (bset h t (bget h p)) else h
-- and from the input
def loadAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, t, h => h
  | n + 1, x, i, e, t, h => if i < e then loadAt n x (i + 1) e (t + 1) (bset h t (rd x i)) else h
structure Top where
  h : Buf
  t : UInt64
-- the digits of k at t
def digitsAt : Nat → UInt64 → UInt64 → Buf → Top
  | 0, k, t, h => { h := h, t := t }
  | n + 1, k, t, h =>
    if k < 10 then { h := bset h t (48 + k), t := t + 1 } else
    let r := digitsAt n (k / 10) t h
    let p := r.t
    { h := bset r.h p (48 + k % 10), t := p + 1 }
def isDig (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 57 then 1 else 0
def isBlk (c : UInt64) : UInt64 := if c == 32 || c == 9 || c == 10 then 1 else 0
-- the first number from i on that is no digit; no blank
def digEnd : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && isDig (bget h i) == 1 then digEnd n h (i + 1) e else i
def blkEnd : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && isBlk (bget h i) == 1 then blkEnd n h (i + 1) e else i
-- the number in the digits p .. e - 1, at most 2^40
def expo : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, i, e, a => a
  | n + 1, h, i, e, a => if i < e then expo n h (i + 1) e (let g : UInt64 := a * 10 + (bget h i - 48); if g < 1099511627776 then g else 1099511627776) else a
def clip (g : UInt64) : UInt64 := if g < 9007199254740993 then g else 9007199254740993
-- a: the number in the first q digits, z: 1 if one behind them is not 0; `.` is passed over
structure Whole10 where
  a : UInt64
  q : UInt64
  z : UInt64
def front : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Whole10
  | 0, h, i, e, q, a, z => { a := a, q := q, z := z }
  | n + 1, h, i, e, q, a, z =>
    if i < e then
      let c := bget h i
      if c == 46 then front n h (i + 1) e q a z else
      if q == 0 then front n h (i + 1) e 0 a (if c == 48 then z else 1) else front n h (i + 1) e (q - 1) (clip (a * 10 + (c - 48))) z
    else { a := a, q := q, z := z }
-- q zerosN behind it
def tens : Nat → UInt64 → UInt64 → UInt64
  | 0, q, a => a
  | n + 1, q, a => if q == 0 || a == 0 || 9007199254740992 < a then a else tens n (q - 1) (clip (a * 10))
-- the number that the text begins with. got: 0 there is none; why: 0 it is k, 1 k and something behind the point, 2 too large; z: 1 if it is zero; to: where it ends
structure Read where
  got : UInt64
  why : UInt64
  k : UInt64
  z : UInt64
  to : UInt64
def valued (h : Buf) (i r q to : UInt64) : Read :=
  let f := front 1099511627776 h i r q 0 0
  let a : UInt64 := tens 1099511627776 f.q f.a
  { got := 1, why := if 9007199254740992 < a then 2 else f.z, k := a, z := if a == 0 && f.z == 0 then 1 else 0, to := to }
-- without a sign
def plainNum (h : Buf) (i e : UInt64) : Read :=
  let p := digEnd 1099511627776 h i e
  let r : UInt64 := if p < e && bget h p == 46 then digEnd 1099511627776 h (p + 1) e else p
  if p == i && (r == p || r == p + 1) then { got := 0, why := 0, k := 0, z := 1, to := i } else
  if r < e && (bget h r == 101 || bget h r == 69) then
    let d : UInt64 := if r + 1 < e && (bget h (r + 1) == 45 || bget h (r + 1) == 43) then r + 2 else r + 1
    let u := digEnd 1099511627776 h d e
    if u == d then valued h i r (p - i) r else
    let x := expo 1099511627776 h d u 0
    valued h i r (if r + 1 < e && bget h (r + 1) == 45 then (if x < p - i then p - i - x else 0) else p - i + x) u
  else valued h i r (p - i) r
-- behind blanks and a sign
def readNum (h : Buf) (i e : UInt64) : Read :=
  let i := blkEnd 1099511627776 h i e
  if i < e && (bget h i == 45 || bget h i == 43) then
    let r := plainNum h (i + 1) e
    { got := r.got, why := r.why, k := if bget h i == 45 then 0 - r.k else r.k, z := r.z, to := r.to }
  else plainNum h i e
-- 1 if the whole text is a number, with blanks around it
def looksNum (h : Buf) (i e : UInt64) : UInt64 := let r := readNum h i e; if r.got == 1 && blkEnd 1099511627776 h r.to e == e then 1 else 0
-- two texts, byte by byte: 0 less, 1 the same, 2 greater
def orderAt : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, i, e, j, f => 1
  | n + 1, h, i, e, j, f =>
    if i < e then (if j < f then (if bget h i < bget h j then 0 else if bget h j < bget h i then 2 else orderAt n h (i + 1) e (j + 1) f) else 2) else if j < f then 0 else 1
def equalAt (h : Buf) (i e j f : UInt64) : UInt64 := if e - i == f - j && orderAt 1099511627776 h i e j f == 1 then 1 else 0
