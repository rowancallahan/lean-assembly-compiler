-- awk: arrays. The elements of all arrays stand in one table in v, in the order in which they came, from the number in 14 on, six numbers each:
--   the owner: the array, 3 + its name, or 2^32 + d for a key that the d-th `for (k in a)` around this place still has to come to; in front of its 33 bits a hash of the key; the key a .. b - 1; the value k c d
-- 13 is how many there are. A name that is an array has the value 5 0 0. In front of the table: how many such loops there are around this place
def six (v : Buf) (j g a b k c d : UInt64) : Buf := put3 (put3 v j g a b) (j + 3) k c d
def tabEnd (v : Buf) : UInt64 := bget v 14 + bget v 13 * 6
-- 1 if the name g is no variable
def isArr (v : Buf) (g : UInt64) : UInt64 := let c := bget v (g * 3 + 12); if g != 0 && (c == 0 || c == 5) then 1 else 0
def hashAt : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, i, e, a => a
  | n + 1, h, i, e, a => if i < e then hashAt n h (i + 1) e ((a * 31 + bget h i) &&& 1073741823) else a
-- the first number of an element: its owner g and the hash of its key a .. b - 1; and the owner again
def tagOf (h : Buf) (g a b : UInt64) : UInt64 := g + hashAt 1099511627776 h a b 0 * 8589934592
def owner (v : Buf) (j : UInt64) : UInt64 := bget v j &&& 8589934591
-- the first element with the first number g and the key a .. b - 1 in j .. m - 1, else m
def findE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64
  | 0, g, a, b, j, m, v, h => m
  | n + 1, g, a, b, j, m, v, h => if !(j < m) then m else if bget v j == g && equalAt h (bget v (j + 1)) (bget v (j + 2)) a b == 1 then j else findE n g a b (j + 6) m v h
-- where that element of the array g is; a new one has no value
def elemR (s : Mem) (g a b : UInt64) : Ans :=
  if isArr s.v g != 1 then bad s 1 else
  let m := tabEnd s.v
  let w := tagOf s.h (g + 3) a b
  let j := findE 1099511627776 w a b (bget s.v 14) m s.v s.h
  if j < m then ok3 s 0 j 0 else
  let c := bget s.v 13
  if !(c < 50000) then bad s 21 else ok3 { v := put3 (bset (six s.v m w a b 1 0 0) 13 (c + 1)) (g * 3 + 12) 5 0 0, h := s.h, o := s.o } 0 m 0
def getE (s : Mem) (g a b : UInt64) : Ans :=
  let r := elemR s g a b
  let j := r.a
  if r.e != 0 then r else ok3 r.s (bget r.s.v (j + 3)) (bget r.s.v (j + 4)) (bget r.s.v (j + 5))
def setE (s : Mem) (g a b k c d : UInt64) : Ans :=
  let r := elemR s g a b
  let j := r.a
  if r.e != 0 then r else ok3 { v := put3 r.s.v (j + 3) k c d, h := r.s.h, o := r.s.o } 1 0 0
-- A place is three numbers: 1 the name a; 3 the field a; 4 + the array, the key a .. b - 1
def getL (s : Mem) (k a b : UInt64) : Ans := if k == 1 then getV s a else if k == 3 then getF s a else getE s (k - 4) a b
def setL (s : Mem) (k a b c d e : UInt64) : Ans := if k == 1 then setV s a c d e else if k == 3 then setF s a c d e else setE s (k - 4) a b c d e
structure Kept where
  v : Buf
  t : UInt64
-- the elements j .. m - 1 without those of g (all is 1) or without the one with the key a .. b - 1 go to t and on
def cutE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Kept
  | 0, all, g, a, b, j, m, t, v, h => { v := v, t := t }
  | n + 1, all, g, a, b, j, m, t, v, h =>
    if !(j < m) then { v := v, t := t } else
    let i := bget v j
    let p := bget v (j + 1)
    let q := bget v (j + 2)
    let k := bget v (j + 3)
    let c := bget v (j + 4)
    let d := bget v (j + 5)
    if i &&& 8589934591 == g && (all == 1 || equalAt h p q a b == 1) then cutE n all g a b (j + 6) m t v h else cutE n all g a b (j + 6) m (t + 6) (six v t i p q k c d) h
def dropR (s : Mem) (all g a b : UInt64) : Ans :=
  if isArr s.v g != 1 then bad s 1 else
  let f := bget s.v 14
  let r := cutE 1099511627776 all (g + 3) a b f (tabEnd s.v) f s.v s.h
  let t := r.t
  ok3 { v := put3 (bset r.v 13 ((t - f) / 6)) (g * 3 + 12) 5 0 0, h := s.h, o := s.o } 0 0 0
def countE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, g, j, m, k, v => k
  | n + 1, g, j, m, k, v => if !(j < m) then k else countE n g (j + 6) m (if owner v j == g then k + 1 else k) v
-- length(x) for the name g
def lengthR (s : Mem) (g : UInt64) : Ans :=
  if g != 0 && bget s.v (g * 3 + 12) == 5 then ok3 s 2 (countE 1099511627776 (g + 3) (bget s.v 14) (tabEnd s.v) 0 s.v) 0 else
  let r := textV s g
  let a := r.a
  let b := r.b
  if r.e != 0 then r else ok3 r.s 2 (b - a) 0
-- the texts of the values from j on (as `waitR` puts them), with p .. q - 1 between them, go to t; ok is 0 if they reach e
def keysAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, j, p, q, t, e, h => { h := h, t := t, ok := 0 }
  | n + 1, j, p, q, t, e, h =>
    let k := bget h j
    let a := bget h (j + 1)
    let b := bget h (j + 2)
    let i := bget h (j + 3)
    if !((if k < 3 then 20 else b - a) + (q - p) < e - t) then { h := h, t := t, ok := 0 } else
    let r := valText k a b t h
    let u := r.t
    if i == 0 then { h := r.h, t := u, ok := 1 } else keysAt n i p q (u + (q - p)) e (again 1099511627776 p q u r.h)
-- the key that the values from j on make: a text, with SUBSEP between them
def keyR (s : Mem) (j : UInt64) : Ans :=
  let r := textV s 6
  let p := r.a
  let q := r.b
  if r.e != 0 then r else
  let t := bget r.s.v 0
  let y := keysAt 1099511627776 j p q t (bget r.s.v 1) r.s.h
  let u := y.t
  if y.ok == 0 then bad { v := r.s.v, h := y.h, o := r.s.o } 21 else ok3 (heapTo r.s.v y.h r.s.o u) 3 t u
-- the element of the array g with the key from j on, as a place; is it there?
def placeR (s : Mem) (g j : UInt64) : Ans :=
  let r := keyR s j
  let a := r.a
  let b := r.b
  if r.e != 0 then r else ok3 r.s (g + 4) a b
def inR (s : Mem) (g j : UInt64) : Ans :=
  let r := keyR s j
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  if isArr r.s.v g != 1 then bad r.s 1 else
  let m := tabEnd r.s.v
  ok3 r.s 2 (if findE 1099511627776 (tagOf r.s.h (g + 3) a b) a b (bget r.s.v 14) m r.s.v r.s.h < m then 1 else 0) 0
-- `delete`; j is 0 for the whole array
def deleteR (s : Mem) (g j : UInt64) : Ans :=
  if j == 0 then dropR s 1 g 0 0 else
  let r := keyR s j
  let a := r.a
  let b := r.b
  if r.e != 0 then r else dropR r.s 0 g a b
-- `for (k in a)`: the keys of g are put behind the table, as elements of the owner l, the first one last; so the next one is always near the end
structure Snap where
  v : Buf
  t : UInt64
  ok : UInt64
def snapE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Snap
  | 0, g, l, f, j, t, e, v => { v := v, t := t, ok := 0 }
  | n + 1, g, l, f, j, t, e, v =>
    if j == f then { v := v, t := t, ok := 1 } else
    let j := j - 6
    if owner v j != g then snapE n g l f j t e v else
    if !(t < e) then { v := v, t := t, ok := 0 } else
    let i := bget v j
    let a := bget v (j + 1)
    let b := bget v (j + 2)
    snapE n g l f j (t + 6) e (six v t (i - g + l) a b 1 0 0)
def snapR (s : Mem) (g : UInt64) : Ans :=
  if isArr s.v g != 1 then bad s 1 else
  let f := bget s.v 14
  let d := bget s.v (f - 1) + 1
  if !(d < 50000) then bad s 21 else
  let m := tabEnd s.v
  let r := snapE 1099511627776 (g + 3) (d + 4294967296) f m m (f + 300000) s.v
  let t := r.t
  if r.ok != 1 then bad { v := r.v, h := s.h, o := s.o } 21 else ok3 { v := bset (bset r.v 13 ((t - f) / 6)) (f - 1) d, h := s.h, o := s.o } 0 0 0
-- behind the last element of g in f .. j - 1; f if there is none
def lastG : Nat → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, g, f, j, v => f
  | n + 1, g, f, j, v => if j == f then f else if owner v (j - 6) == g then j else lastG n g f (j - 6) v
-- the next key of the innermost loop becomes the value of the name x; the answer is 1 if there was one, else 0, and the loop is over
def popR (s : Mem) (x : UInt64) : Ans :=
  let f := bget s.v 14
  let d := bget s.v (f - 1)
  let m := tabEnd s.v
  let j := lastG 1099511627776 (d + 4294967296) f m s.v
  if j == f then ok3 (setCell s (f - 1) (d - 1)) 0 0 0 else
  let a := bget s.v (j - 5)
  let b := bget s.v (j - 4)
  let r := cutE 1099511627776 1 0 0 0 j m (j - 6) s.v s.h
  let t := r.t
  let r := setV { v := bset r.v 13 ((t - f) / 6), h := s.h, o := s.o } x 3 a b
  if r.e != 0 then r else ok3 r.s 1 0 0
-- the innermost loop ends early: its keys go
def unsnapR (s : Mem) (k : UInt64) : Ans :=
  let f := bget s.v 14
  let d := bget s.v (f - 1)
  let r := cutE 1099511627776 1 (d + 4294967296) 0 0 f (tabEnd s.v) f s.v s.h
  let t := r.t
  ok3 { v := bset (bset r.v 13 ((t - f) / 6)) (f - 1) (d - 1), h := s.h, o := s.o } k 0 0
-- the pieces i .. m - 1 become the elements c, c + 1 .. of g; the keys are written to p and on
def piecesE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Moved
  | 0, g, i, m, c, t, e, p, q, v, h => { b := v, h := h, t := p, ok := 0 }
  | n + 1, g, i, m, c, t, e, p, q, v, h =>
    if !(i < m) then { b := v, h := h, t := p, ok := 1 } else
    if !(t < e) || !(20 < q - p) then { b := v, h := h, t := p, ok := 0 } else
    let a := bget h (i + 1)
    let b := bget h (i + 2)
    let r := digitsAt 20 c p h
    let u := r.t
    piecesE n g (i + 3) m (c + 1) (t + 6) e u q (six v t (tagOf r.h g p u) p u 4 a b) r.h
-- `split`: the text p .. q - 1 into the array g; the text a .. b - 1 separates, as a pattern if w is 1
def splitA (s : Mem) (g p q w a b : UInt64) : Ans :=
  let r := partsR s p q w a b
  let i := r.a
  let u := r.b
  if r.e != 0 then r else
  let r := dropR (heapTo r.s.v r.s.h r.s.o u) 1 g 0 0
  if r.e != 0 then r else
  let f := bget r.s.v 14
  let t := tabEnd r.s.v
  let n : UInt64 := (u - i) / 3
  let y := piecesE 1099511627776 (g + 3) i u 1 t (f + 300000) u (bget r.s.v 1) r.s.v r.s.h
  let z := y.t
  if y.ok != 1 then bad { v := y.b, h := y.h, o := r.s.o } 21 else ok3 { v := bset (bset y.b 13 ((t - f) / 6 + n)) 0 z, h := y.h, o := r.s.o } 2 n 0
def splitF (s : Mem) (g p q : UInt64) : Ans :=
  let r := textV s 3
  let a := r.a
  let b := r.b
  if r.e != 0 then r else splitA r.s g p q 0 a b
