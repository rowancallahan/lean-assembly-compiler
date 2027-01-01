-- awk: `printf` and `sprintf`
-- what stands between a % and its letter: l 1 for a -, z 1 for a 0, the width w, p 0 or 1 + the digits behind the point; the letter is at `to`
structure Dir where
  l : UInt64
  z : UInt64
  w : UInt64
  p : UInt64
  to : UInt64
def flagAt : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Dir
  | 0, h, i, e, l, z => { l := l, z := z, w := 0, p := 0, to := i }
  | n + 1, h, i, e, l, z =>
    if !(i < e) then { l := l, z := z, w := 0, p := 0, to := i } else
    let c := bget h i
    if c == 45 then flagAt n h (i + 1) e 1 z else if c == 48 then flagAt n h (i + 1) e l 1 else { l := l, z := z, w := 0, p := 0, to := i }
def dirAt (h : Buf) (i e : UInt64) : Dir :=
  let f := flagAt 1099511627776 h i e 0 0
  let l := f.l
  let z := f.z
  let i := f.to
  let q := digEnd 1099511627776 h i e
  let w := expo 1099511627776 h i q 0
  if !(q < e && bget h q == 46) then { l := l, z := z, w := w, p := 0, to := q } else
  let r := digEnd 1099511627776 h (q + 1) e
  { l := l, z := z, w := w, p := 1 + expo 1099511627776 h (q + 1) r 0, to := r }
def fillAt : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, k, c, t, h => h
  | n + 1, k, c, t, h => if k == 0 then h else fillAt n (k - 1) c (t + 1) (bset h t c)
-- at t: b blanks, a - if g is 1, z times 0, the text p .. q - 1, d blanks
def emit (b g z p q d t : UInt64) (h : Buf) : Top :=
  let u : UInt64 := t + b + g
  let h := fillAt 1099511627776 z 48 u (bset (fillAt 1099511627776 b 32 t h) (t + b) 45)
  let x : UInt64 := u + z + (q - p)
  { h := fillAt 1099511627776 d 32 x (again 1099511627776 p q (u + z) h), t := x + d }
-- the same in a field of the width w, on the left if l is 1. The answer is the new t
def fieldR (s : Mem) (l w g z p q t : UInt64) : Ans :=
  let x : UInt64 := g + z + (q - p)
  let b : UInt64 := if x < w then w - x else 0
  if !(x + b + 1 < bget s.v 1 - t) then bad s 21 else
  let r := emit (if l == 1 then 0 else b) g z p q (if l == 1 then b else 0) t s.h
  let u := r.t
  ok3 { v := s.v, h := r.h, o := s.o } 0 u 0
-- one % with the letter c, for the value k a b; its digits stand at u first
def wholeF (s : Mem) (l z w p t u k a b : UInt64) : Ans :=
  let r := asNum s 1 k a b
  let n := r.a
  if r.e != 0 then r else
  let y := digitsAt 20 (size53 n) u r.s.h
  let e : UInt64 := if n == 0 && p == 1 then u else y.t
  let g := isNeg n
  fieldR { v := r.s.v, h := y.h, o := r.s.o } l w g (if z == 1 && l == 0 && p == 0 then (if g + (e - u) < w then w - (g + (e - u)) else 0) else if p == 0 then 0 else if e - u < p - 1 then p - 1 - (e - u) else 0) u e t
def textF (s : Mem) (l w p t u k a b : UInt64) : Ans :=
  if k == 2 then
    let y := numText a u s.h
    let e := y.t
    fieldR { v := s.v, h := y.h, o := s.o } l w 0 0 u (if p != 0 && p - 1 < e - u then u + (p - 1) else e) t
  else if k == 1 then fieldR s l w 0 0 0 0 t else fieldR s l w 0 0 a (if p != 0 && p - 1 < b - a then a + (p - 1) else b) t
def byteF (s : Mem) (l w t u k a b : UInt64) : Ans :=
  if isNumber s.h k a b == 1 then
    let r := asNum s 1 k a b
    let n := r.a
    if r.e != 0 then r else fieldR { v := r.s.v, h := bset r.s.h u (n &&& 255), o := r.s.o } l w 0 0 u (u + 1) t
  else fieldR { v := s.v, h := bset s.h u (if a == b then 0 else bget s.h a), o := s.o } l w 0 0 u (u + 1) t
def convR (s : Mem) (c l z w p t k a b : UInt64) : Ans :=
  if !(w + p + 100 < bget s.v 1 - t) then bad s 21 else
  let u : UInt64 := t + w + p + 20
  if c == 100 || c == 105 then wholeF s l z w p t u k a b else if c == 115 then textF s l w p t u k a b else if c == 99 then byteF s l w t u k a b else bad s 9
-- the format i .. e - 1 with the values from j on (as `waitR` puts them) goes to t. The answer is where it ends
def formAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Mem → Ans
  | 0, i, e, j, t, s => bad s 21
  | n + 1, i, e, j, t, s =>
    if !(i < e) then ok3 s 0 t 0 else
    if !(1 < bget s.v 1 - t) then bad s 21 else
    let c := bget s.h i
    if c != 37 then formAt n (i + 1) e j (t + 1) { v := s.v, h := bset s.h t c, o := s.o } else
    if i + 1 < e && bget s.h (i + 1) == 37 then formAt n (i + 2) e j (t + 1) { v := s.v, h := bset s.h t 37, o := s.o } else
    let d := dirAt s.h (i + 1) e
    let w := d.w
    let p := d.p
    let i := d.to
    if 65536 < w || 65537 < p || !(i < e) || j == 0 then bad s 9 else
    let r := convR s (bget s.h i) d.l d.z w p t (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2))
    let u := r.a
    if r.e != 0 then r else formAt n (i + 1) e (bget r.s.h (j + 3)) u r.s
-- the values from j on: a format and what belongs to it
def formR (s : Mem) (j : UInt64) : Ans :=
  let r := asText s (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2))
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let p := bget r.s.v 0
  let r := formAt 1099511627776 a b (bget r.s.h (j + 3)) p r.s
  let u := r.a
  if r.e != 0 then r else ok3 (heapTo r.s.v r.s.h r.s.o u) 3 p u
