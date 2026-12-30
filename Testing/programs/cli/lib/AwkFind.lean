-- awk: `~`, `match`, `sub` and `gsub`. The pattern is the text d .. e - 1
-- does it fit somewhere in the text a .. b - 1? no is the answer if it does not
def fitsR (s : Mem) (no a b d e : UInt64) : Ans :=
  let r := patR s d e
  let z := r.a
  if r.e != 0 then r else
  let y := first r.s.h z a a b r.s.v
  let k := y.k
  ok3 { v := y.b, h := r.s.h, o := r.s.o } 2 (if k == 0 then no else 1 - no) 0
-- RSTART and RLENGTH are the cells 36 and 39
def matchR (s : Mem) (a b d e : UInt64) : Ans :=
  let r := patR s d e
  let z := r.a
  if r.e != 0 then r else
  let g := first r.s.h z a a b r.s.v
  let k := g.k
  let y := g.t
  let x : UInt64 := b + 1 - k
  let i : UInt64 := if k == 0 then 0 else x - a + 1
  ok3 { v := put3 (put3 g.b 36 2 i 0) 39 2 (if k == 0 then 0 - 1 else y - x) 0, h := r.s.h, o := r.s.o } 2 i 0
-- the new text i .. e - 1 for the match a .. b - 1 goes to t, below m; k backslashes stand in front of i: they are there already, and a & takes back what is too much
def newAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, k, i, e, a, b, t, m, h => { h := h, t := t, ok := 0 }
  | n + 1, k, i, e, a, b, t, m, h =>
    if !(i < e) then { h := h, t := t, ok := 1 } else
    if !(b - a + 1 < m - t) then { h := h, t := t, ok := 0 } else
    let c := bget h i
    if c == 92 then newAt n (k + 1) (i + 1) e a b (t + 1) m (bset h t 92) else
    if c != 38 then newAt n 0 (i + 1) e a b (t + 1) m (bset h t c) else
    let u : UInt64 := t - (k - k / 2)
    if k % 2 == 1 then newAt n 0 (i + 1) e a b (u + 1) m (bset h u 38) else newAt n 0 (i + 1) e a b (u + (b - a)) m (again 1099511627776 a b u h)
structure Repl where
  h : Buf
  b : Buf
  t : UInt64
  k : UInt64
  ok : UInt64
-- the rest a .. e - 1 as it is
def restAt (a e t m k : UInt64) (b h : Buf) : Repl := if !(e - a < m - t) then { h := h, b := b, t := t, k := k, ok := 0 } else { h := again 1099511627776 a e t h, b := b, t := t + (e - a), k := k, ok := 1 }
-- The text i .. e - 1 with its matches replaced by p .. q - 1, from a on, goes to t; all of them if g is 1. u is 1 if a match ended at a: an empty one there does not count. k counts them
def replAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Repl
  | 0, g, z, i, a, e, u, p, q, t, m, k, b, h => { h := h, b := b, t := t, k := k, ok := 0 }
  | n + 1, g, z, i, a, e, u, p, q, t, m, k, b, h =>
    let r := first h z i a e b
    let y := r.t
    let x : UInt64 := e + 1 - r.k
    if r.k == 0 then restAt a e t m k r.b h else
    if u == 1 && x == a && y == a then
      if !(a < e) then { h := h, b := r.b, t := t, k := k, ok := 1 } else
      if !(1 < m - t) then { h := h, b := r.b, t := t, k := k, ok := 0 } else
      replAt n g z i (a + 1) e 0 p q (t + 1) m k r.b (bset h t (bget h a))
    else
    if !(x - a < m - t) then { h := h, b := r.b, t := t, k := k, ok := 0 } else
    let j := newAt 1099511627776 0 p q x y (t + (x - a)) m (again 1099511627776 a x t h)
    let v := j.t
    if j.ok != 1 then { h := j.h, b := r.b, t := v, k := k, ok := 0 } else
    if g == 1 then replAt n g z i y e 1 p q v m (k + 1) r.b j.h else restAt y e v m (k + 1) r.b j.h
-- in the place l, i (1 a name, 3 a field); p .. q - 1 is the new text
def subR (s : Mem) (g d e p q l i : UInt64) : Ans :=
  let r := getL s l i
  let c := r.k
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let r := asText r.s c a b
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let r := patR r.s d e
  let z := r.a
  if r.e != 0 then r else
  let t := bget r.s.v 0
  let y := replAt 1099511627776 g z a a b 0 p q t (bget r.s.v 1) 0 r.s.v r.s.h
  let u := y.t
  let k := y.k
  if y.ok != 1 then bad { v := y.b, h := y.h, o := r.s.o } 21 else
  if k == 0 then ok3 { v := y.b, h := y.h, o := r.s.o } 2 0 0 else
  let r := setL (heapTo y.b y.h r.s.o u) l i 3 t u 
  if r.e != 0 then r else ok3 r.s 2 k 0
