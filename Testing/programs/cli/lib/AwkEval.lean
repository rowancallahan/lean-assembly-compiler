-- the place l i j becomes the value c a b, and that is the value of all
def storeR (s : Mem) (l i j c a b : UInt64) : Ans := let r := setL s l i j c a b; if r.e != 0 then r else ok3 r.s c a b
-- what stands at the place l i j as a number
def placeNum (s : Mem) (l i j : UInt64) : Ans := let r := getL s l i j; let c := r.k; let a := r.a; let b := r.b; if r.e != 0 then r else asNum r.s 0 c a b
def assignR (s : Mem) (l i j o b : UInt64) : Ans :=
  let r := placeNum s l i j
  let a := r.a
  if r.e != 0 then r else
  let r := calcR r.s o a b
  let c := r.a
  if r.e != 0 then r else storeR r.s l i j 2 c 0
def incrR (s : Mem) (l i j y z : UInt64) : Ans :=
  let r := placeNum s l i j
  let a := r.a
  if r.e != 0 then r else
  let r := calcR r.s 0 a z
  let b := r.a
  if r.e != 0 then r else
  let r := setL r.s l i j 2 b 0
  if r.e != 0 then r else ok3 r.s 2 (if y == 1 then b else a) 0
-- a statement is done: 0 go on
def doneR (v h : Buf) (o : Bytes) : Ans := tidyUp { v := v, h := h, o := o }
def substrFrom (a b d : UInt64) : UInt64 := if isNeg d == 1 || d == 0 then a else if b - a < d - 1 then b else a + (d - 1)
def substrTo (a b d : UInt64) : UInt64 := if isNeg d == 1 then a else if b - a < d then b else a + d
-- what has no value in it to work out first. i: the first argument of a function
def leafR (m c k x y i : UInt64) (t : Buf) (s : Mem) : Ans :=
  if m == 3 then ok3 s 0 0 0 else if m == 6 then ok3 s 3 x y else
  if m == 4 then (if c == 3 then ok3 s 1 x 0 else bad s 1) else
  if m == 5 then
    (if c == 30 then doneR s.v s.h (outName s.v s.h 5 (outAt 1099511627776 s.h (bget s.v 4) (bget s.v 5) s.o)) else if c == 33 then ok3 s 0 0 0 else if c == 43 then dropR s 1 x 0 0 else ok3 s (c - 36) 0 0)
  else if c == 1 then ok3 s 2 x 0 else if c == 2 then ok3 s 3 x y else
  if c == 18 then fitsR s 0 (bget s.v 4) (bget s.v 5) x y else if c != 17 then bad s 1 else
  if bget t y == 21 then ok3 s 2 (bget s.v 5 - bget s.v 4) 0 else
  if x == 10 then bad s 1 else lengthR s (bget t (i + 1))
-- 1 if the second argument of `split`, the node j has it, is no name
def noName (j : UInt64) (t : Buf) : UInt64 := if bget t (bget t (j + 1)) == 3 then 0 else 1
def isLeaf (m c x y i : UInt64) (t : Buf) : UInt64 :=
  if m == 1 || m == 2 then 0 else if m == 6 then 1 else if m == 3 then (if c == 21 then 1 else 0) else if m == 4 then (if c == 4 || c == 22 then 0 else 1) else
  if m == 5 then (if c == 30 && bget t x == 21 || c == 33 || 37 ≤ c && c ≤ 40 || c == 43 && bget t y == 21 then 1 else 0) else
  if c == 1 || c == 2 || !(3 ≤ c && c ≤ 16) && c != 17 && c != 19 && c != 22 && c != 23 || c == 17 && (x == 0 && (bget t y == 21 || bget t i == 3) || x == 10 && noName (bget t (y + 2)) t == 1) then 1 else 0
-- how and at which node the first value is worked out; in the same way the second
def firstM (m c x : UInt64) (q : UInt64) : UInt64 :=
  if m == 1 || m == 2 || m == 3 then 0 else if m == 4 then (if c == 22 then 3 else 1) else
  if m == 5 then (if c == 30 || c == 42 || c == 43 then 3 else if c == 32 || c == 36 then 5 else if c == 41 then 1 else 0) else
  if 3 ≤ c && c ≤ 6 || c == 22 then 4 else if c == 23 then 3 else if c == 12 || c == 19 then 2 else if c == 13 || c == 14 then 1 else if c == 17 then (if x == 5 then (if q == 1 then 1 else 0) else if x == 7 || x == 8 then 6 else if x == 9 then 3 else 2) else 0
def secondM (m c x z : UInt64) : UInt64 :=
  if m == 3 then 3 else if m == 5 then (if c == 35 then 5 else 0) else
  if c == 5 then (if z == 0 then 0 else 1) else if c == 12 then 2 else if c == 13 then 1 else if c == 19 then 6 else if c == 17 then (if x == 2 || x == 7 || x == 8 || x == 10 then 2 else if x == 6 then 6 else 1) else 0
def printfR (s : Mem) (j : UInt64) : Ans :=
  let r := formR s j
  let p := r.a
  let q := r.b
  if r.e != 0 then r else doneR r.s.v r.s.h (outAt 1099511627776 r.s.h p q r.s.o)
-- the node of the first value; k is the node itself, i the first argument
def firstK (m c k x y i q : UInt64) (t : Buf) : UInt64 :=
  if m == 1 || m == 2 || m == 0 && (c == 3 || c == 4 || c == 22) then k else if m == 0 && c == 17 then (if x == 5 && q == 1 then bget t (i + 1) else if x == 9 then y else i) else if c == 22 || c == 23 || c == 43 then y else x
-- 1 if a function needs less than it may seem: the argument of `int` is a quotient; `split` has no third argument or a pattern
def lone (x y i : UInt64) (t : Buf) : UInt64 :=
  if x == 10 then (let j := bget t (bget t (y + 2) + 2); if bget t j == 21 || bget t (bget t (j + 1)) == 18 then 1 else 0) else if bget t i == 13 && bget t (i + 3) == 3 then 1 else 0
-- `split` without a value that separates; its arguments stand from the node y on
def splitO (s : Mem) (y a b : UInt64) (t : Buf) : Ans :=
  let j := bget t (y + 2)
  let g := bget t (bget t (j + 1) + 1)
  let u := bget t (j + 2)
  if bget t u == 21 then splitF s g a b else
  let p := bget t (u + 1)
  splitA s g a b 1 (bget t (p + 1)) (bget t (p + 2))
-- the answer after one value, k a b
def oneR (m c x y z k a b : UInt64) (t : Buf) (s : Mem) : Ans :=
  if m == 1 then asNum s 0 k a b else if m == 2 then asText s k a b else if m == 4 then (if c == 22 then placeR s x a else ok3 s 3 a 0) else
  if m == 5 then
    (if c == 30 then doneR s.v s.h (outName s.v s.h 5 (outList 1099511627776 s.v s.h a s.o)) else if c == 31 then doneR s.v s.h s.o else if c == 42 then printfR s a else if c == 43 then deleteR s x a else if c == 41 then ok3 (setCell s 6 (a % 256)) 4 0 0 else ok3 s 0 0 0)
  else if c == 3 || c == 4 || c == 22 then getL s k a b else if c == 6 then incrR s k a b y z else if c == 23 then inR s x a else
  if c == 8 || c == 9 then ok3 s 2 (isTrue1 s.h k a b) 0 else if c == 10 then ok3 s 2 (1 - isTrue1 s.h k a b) 0 else
  if c == 14 then ok3 s 2 (0 - a) 0 else if x == 0 then ok3 s 2 (b - a) 0 else if x == 5 then asNum s 1 k a b else if x == 9 then formR s a else if x == 10 then splitO s y a b t else caseR s (x - 3) a b
-- after two, k a b and l d e; g is 1 if no third one follows
def twoR (m c x y z k a b l d e : UInt64) (t : Buf) (s : Mem) : Ans :=
  if m == 3 then waitR s k a b d else
  if c == 5 then (if z == 0 then storeR s k a b l d e else assignR s k a b (z - 1) d) else
  if c == 8 || c == 9 then ok3 s 2 (isTrue1 s.h l d e) 0 else if c == 11 then compareR s z k a b l d e else if c == 12 then catR s a b d e else if c == 13 then calcR s z a d else if c == 19 then fitsR s z a b d e else
  if x == 1 then ok3 s 3 (substrFrom a b d) b else if x == 2 then ok3 s 2 (findAt 1099511627776 s.h a b d e 1) 0 else
  if x == 6 then matchR s a b d e else if x == 7 || x == 8 then subR s (x - 7) a b d e 3 0 0 else if x == 10 then splitA s (bget t (bget t (bget t (y + 2) + 1) + 1)) a b 0 d e else
  if d == 0 then bad s 4 else ok3 s 2 (signed (if isNeg a == isNeg d then 0 else 1) (size53 a / size53 d)) 0
-- 1 if one value is enough; h is 1 if it is true
def enough (m c x h q : UInt64) : UInt64 :=
  if m == 1 || m == 2 || m == 4 then 1 else if m == 3 then 0 else
  if m == 5 then (if c == 30 || c == 31 || c == 42 || c == 41 || c == 43 || c == 35 && h != 1 then 1 else 0) else
  if c == 5 || c == 11 || c == 12 || c == 13 || c == 19 || c == 8 && h != 1 || c == 9 && h == 1 || c == 17 && (x == 1 || x == 2 || 5 < x && x != 9 && (x != 10 || q != 1) || x == 5 && q == 1) then 0 else 1
-- m: 0 the value of the node k; 1 as a number; 2 as a text; 3 the list of values from k on; 4 what stands on the left of an =: 1 and the name a, or 3 and the number a of the field; 6 as the text of a pattern
-- 5 the statement k; the answer is 0 go on, 1 break, 2 continue, 3 next, 4 exit
def evalR : Nat → UInt64 → UInt64 → Buf → Mem → Ans
  | 0, m, k, t, s => bad s 8
  | n + 1, m, k, t, s =>
    let c := bget t k
    let x := bget t (k + 1)
    let y := bget t (k + 2)
    let z := bget t (k + 3)
    let i := bget t (y + 1)
    let q := lone x y i t
    if m == 7 then
      let r := popR s x
      if r.e != 0 || r.k == 0 then r else
      let r := evalR n 5 z t r.s
      let f := r.k
      if r.e != 0 then r else if f == 1 then unsnapR r.s 0 else if 2 < f then unsnapR r.s f else evalR n 7 k t r.s
    else
    if m == 5 && c == 44 then
      let r := snapR s y
      if r.e != 0 then r else evalR n 7 k t r.s
    else
    if m == 0 && c == 16 then evalR n 0 x t s else
    if m == 0 && c == 15 then evalR n 1 x t s else
    if m == 6 && c != 18 then evalR n 2 k t s else
    if isLeaf m c x y i t == 1 then leafR m c k x y i t s else
    let r := evalR n (firstM m c x q) (firstK m c k x y i q t) t s
    let k1 := r.k
    let a := r.a
    let b := r.b
    if r.e != 0 then r else
    if m == 0 && c == 7 then (if isTrue1 r.s.h k1 a b == 1 then evalR n 0 y t r.s else evalR n 0 z t r.s) else
    if m == 5 && c == 34 then (if isTrue1 r.s.h k1 a b == 1 then evalR n 5 y t r.s else evalR n 5 z t r.s) else
    if m == 5 && c == 32 then (if k1 != 0 then r else evalR n 5 y t r.s) else
    if m == 5 && c == 36 && k1 == 1 then ok3 r.s 0 0 0 else
    if m == 5 && c == 36 && 2 < k1 then r else
    if enough m c x (if m == 5 && c == 35 || m == 0 && (c == 8 || c == 9) then isTrue1 r.s.h k1 a b else 0) q == 1 then oneR m c x y z k1 a b t r.s else
    let r := evalR n (secondM m c x z) (if m == 0 && c == 17 then (if x == 5 then bget t (i + 2) else if x == 10 then bget t (bget t (bget t (y + 2) + 2) + 1) else bget t (bget t (y + 2) + 1)) else y) t r.s
    let l := r.k
    let d := r.a
    let e := r.b
    if r.e != 0 then r else
    if m == 5 && c == 36 then (if isTrue1 r.s.h l d e == 1 then evalR n 5 k t r.s else ok3 r.s 0 0 0) else
    if m == 5 && l == 1 then ok3 r.s 0 0 0 else
    if m == 5 && 2 < l then r else
    let j := bget t (bget t (y + 2) + 2)
    if m != 5 && (m != 0 || c != 17 || x != 1 && x != 7 && x != 8 || bget t j == 21) then twoR m c x y z k1 a b l d e t r.s else
    let r := if m == 5 then evalR n 5 z t r.s else evalR n (if x == 1 then 1 else 4) (bget t (j + 1)) t r.s
    let u := r.a
    let w := r.k
    if r.e != 0 then r else
    if m == 5 then evalR n 5 k t r.s else if x != 1 then subR r.s (x - 7) a b d e w u r.b else let f := substrFrom a b d; ok3 r.s 3 f (substrTo f b u)
