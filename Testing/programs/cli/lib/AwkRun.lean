-- awk: running the tree
-- A value is three numbers: 1 nothing, 2 the number a, 3 the text a .. b - 1 of h, 4 the same, from the input; in the table of names also 0 never set and 5 an array
-- h: all texts, then room in two halves of which one is in use. v, by number:
--   0 where the free room begins, 1 where it ends, 2 the number of fields, 3 where they are (in h, three numbers each), 4 .. 5 the line, 6 the exit status
--   7 where the first half begins, 8 where the second, 9 the number in 0 above which `tidyUp` works, 11 the kind of the line: 1, 3 or 4, 10 where the numbers for ranges begin: 1 for a rule that is inside its range; 13, 14 the table of the arrays (lib/AwkTable.lean), it is behind them
--   from 12 on the values of the names: NF (not used) NR FNR FS OFS ORS SUBSEP FILENAME RSTART RLENGTH CONVFMT OFMT, then the program's own
structure Mem where
  v : Buf
  h : Buf
  o : Bytes
-- e: 0 fine, else the reason why it stopped: 1 the program, 2 no whole number, 3 too large, 4 division by zero, 5 no such field, 7 the pattern, 8 too many steps, 20 not there yet, 21 no room; for 2 and 3 the text a .. b - 1 says where
structure Ans where
  s : Mem
  e : UInt64
  k : UInt64
  a : UInt64
  b : UInt64
def heapTo (v h : Buf) (o : Bytes) (t : UInt64) : Mem := { v := bset v 0 t, h := h, o := o }
def setCell (s : Mem) (i c : UInt64) : Mem := { v := bset s.v i c, h := s.h, o := s.o }
def bad (s : Mem) (e : UInt64) : Ans := { s := s, e := e, k := 0, a := 0, b := 0 }
def ok3 (s : Mem) (k a b : UInt64) : Ans := { s := s, e := 0, k := k, a := a, b := b }
def put3 (b : Buf) (i k a c : UInt64) : Buf := bset (bset (bset b i k) (i + 1) a) (i + 2) c
-- 1 if n numbers more fit
def hasRoom (v : Buf) (n : UInt64) : UInt64 := if n < bget v 1 - bget v 0 then 1 else 0
-- the text of the number a at t
def numText (a t : UInt64) (h : Buf) : Top := if isNeg a == 1 then digitsAt 20 (0 - a) (t + 1) (bset h t 45) else digitsAt 20 a t h
def asText (s : Mem) (k a b : UInt64) : Ans :=
  if k == 1 then ok3 s 3 0 0 else if k != 2 then ok3 s 3 a b else
  if hasRoom s.v 20 != 1 then bad s 21 else
  let p := bget s.v 0
  let r := numText a p s.h
  let q := r.t
  ok3 (heapTo s.v r.h s.o q) 3 p q
-- the value as a number; c is 1 if what is behind the point may be cut off
def asNum (s : Mem) (c k a b : UInt64) : Ans :=
  if k == 2 then ok3 s 2 a 0 else if k == 1 then ok3 s 2 0 0 else
  let r := readNum s.h a b
  if r.got == 0 then ok3 s 2 0 0 else
  if r.why == 2 || r.why == 1 && c == 0 then { s := s, e := r.why + 1, k := 0, a := a, b := r.to } else ok3 s 2 r.k 0
def isNumber (h : Buf) (k a b : UInt64) : UInt64 := if k == 1 || k == 2 then 1 else if k == 3 then 0 else looksNum h a b
def isTrue1 (h : Buf) (k a b : UInt64) : UInt64 :=
  if k == 1 then 0 else if k == 2 then (if a == 0 then 0 else 1) else
  if k == 4 && looksNum h a b == 1 then 1 - (readNum h a b).z else if a == b then 0 else 1
def opSign (o : UInt64) : UInt64 := if o == 0 then 43 else if o == 1 then 45 else if o == 2 then 42 else if o == 3 then 47 else if o == 4 then 37 else 94
def calcR (s : Mem) (o a b : UInt64) : Ans :=
  let c := calc53 o a b
  if c.why == 0 then ok3 s 2 c.k 0 else if c.why == 3 then bad s 4 else
  if hasRoom s.v 50 != 1 then bad s 21 else
  let p := bget s.v 0
  let r := numText a p s.h
  let q := r.t
  let r := numText b (q + 3) (put3 r.h q 32 (opSign o) 32)
  let q := r.t
  { s := heapTo s.v r.h s.o q, e := if c.why == 1 then 2 else 3, k := 0, a := p, b := q }
def catR (s : Mem) (a b c d : UInt64) : Ans :=
  let p := bget s.v 0
  let q : UInt64 := p + (b - a)
  let e : UInt64 := q + (d - c)
  if hasRoom s.v (b - a + (d - c)) != 1 then bad s 21 else ok3 (heapTo s.v (again 1099511627776 c d q (again 1099511627776 a b p s.h)) s.o e) 3 p e
def holds1 (o c : UInt64) : UInt64 := if (if o == 0 then c == 0 else if o == 1 then c != 2 else if o == 2 then c == 1 else if o == 3 then c != 1 else if o == 4 then c != 0 else c == 2) then 1 else 0
def orderNum (a b : UInt64) : UInt64 := if a == b then 1 else if a + 9223372036854775808 < b + 9223372036854775808 then 0 else 2
def compareN (s : Mem) (o k a b l c d : UInt64) : Ans :=
  let r := asNum s 0 k a b
  let i := r.a
  if r.e != 0 then r else
  let r := asNum r.s 0 l c d
  let j := r.a
  if r.e != 0 then r else ok3 r.s 2 (holds1 o (orderNum i j)) 0
def compareT (s : Mem) (o k a b l c d : UInt64) : Ans :=
  let r := asText s k a b
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let r := asText r.s l c d
  let c := r.a
  let d := r.b
  if r.e != 0 then r else ok3 r.s 2 (holds1 o (orderAt 1099511627776 r.s.h a b c d)) 0
def compareR (s : Mem) (o k a b l c d : UInt64) : Ans := if isNumber s.h k a b == 1 && isNumber s.h l c d == 1 then compareN s o k a b l c d else compareT s o k a b l c d
-- the value of the name k; of the field n, 0 is the line
def getV (s : Mem) (k : UInt64) : Ans := if k == 0 then ok3 s 2 (bget s.v 2) 0 else let j : UInt64 := k * 3 + 12; if bget s.v j == 0 then ok3 s 1 0 0 else if bget s.v j == 5 then bad s 1 else ok3 s (bget s.v j) (bget s.v (j + 1)) (bget s.v (j + 2))
def textV (s : Mem) (k : UInt64) : Ans := let r := getV s k; let c := r.k; let a := r.a; let b := r.b; if r.e != 0 then r else asText r.s c a b
def getF (s : Mem) (n : UInt64) : Ans :=
  if isNeg n == 1 then bad s 5 else if n == 0 then ok3 s (bget s.v 11) (bget s.v 4) (bget s.v 5) else if bget s.v 2 < n then ok3 s 4 0 0 else
  let j : UInt64 := bget s.v 3 + (n * 3 - 3)
  ok3 s (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2))
-- the texts of the n values from j on, with p .. q - 1 between them, at t; ok is 0 if they reach e
structure Join where
  h : Buf
  t : UInt64
  ok : UInt64
def valText (k a b t : UInt64) (h : Buf) : Top := if k == 2 then numText a t h else if k == 1 then { h := h, t := t } else { h := again 1099511627776 a b t h, t := t + (b - a) }
def joinAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, j, m, p, q, t, e, h => { h := h, t := t, ok := 0 }
  | n + 1, j, m, p, q, t, e, h =>
    if m == 0 then { h := h, t := t, ok := 1 } else
    let k := bget h j
    let a := bget h (j + 1)
    let b := bget h (j + 2)
    if !((if k < 3 then 20 else b - a) + (q - p) < e - t) then { h := h, t := t, ok := 0 } else
    let r := valText k a b t h
    let u := r.t
    if m == 1 then { h := r.h, t := u, ok := 1 } else joinAt n (j + 3) (m - 1) p q (u + (q - p)) e (again 1099511627776 p q u r.h)
-- the line out of the fields
def rebuildR (s : Mem) : Ans :=
  let r := textV s 4
  let p := r.a
  let q := r.b
  if r.e != 0 then r else
  let t := bget r.s.v 0
  let j := joinAt 1099511627776 (bget r.s.v 3) (bget r.s.v 2) p q t (bget r.s.v 1) r.s.h
  let u := j.t
  if j.ok == 0 then bad { v := r.s.v, h := j.h, o := r.s.o } 21 else ok3 { v := bset (bset (bset (bset r.s.v 0 u) 4 t) 5 u) 11 3, h := j.h, o := r.s.o } 1 0 0
def emptyF : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, i, e, h => h
  | n + 1, i, e, h => if i < e then emptyF n (i + 3) e (put3 h i 4 0 0) else h
-- the same fields in a new place, n of them
def resizeR (s : Mem) (n : UInt64) : Ans :=
  let c := bget s.v 2
  let f := bget s.v 3
  let t := bget s.v 0
  let d : UInt64 := if n < c then n else c
  if hasRoom s.v (n * 3) != 1 then bad s 21 else
  ok3 { v := bset (bset (bset s.v 0 (t + n * 3)) 2 n) 3 t, h := emptyF 1099511627776 (t + d * 3) (t + n * 3) (again 1099511627776 f (f + d * 3) t s.h), o := s.o } 1 0 0
-- the pieces of the text i .. e - 1 as fields from t on; ok is 0 if they reach m
def blkNext : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && isBlk (bget h i) == 0 then blkNext n h (i + 1) e else i
def splitB : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, i, e, t, m, h => { h := h, t := t, ok := 0 }
  | n + 1, i, e, t, m, h =>
    let i := blkEnd 1099511627776 h i e
    if !(i < e) then { h := h, t := t, ok := 1 } else
    if !(3 < m - t) then { h := h, t := t, ok := 0 } else
    let j := blkNext 1099511627776 h i e
    splitB n j e (t + 3) m (put3 h t 4 i j)
def splitC : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, c, i, e, t, m, h => { h := h, t := t, ok := 0 }
  | n + 1, c, i, e, t, m, h =>
    if !(3 < m - t) then { h := h, t := t, ok := 0 } else
    let j := charNext 1099511627776 h c i e
    if j < e then splitC n c (j + 1) e (t + 3) m (put3 h t 4 i j) else { h := put3 h t 4 i j, t := t + 3, ok := 1 }
def splitE : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, i, e, t, m, h => { h := h, t := t, ok := 0 }
  | n + 1, i, e, t, m, h =>
    if !(i < e) then { h := h, t := t, ok := 1 } else
    if !(3 < m - t) then { h := h, t := t, ok := 0 } else splitE n (i + 1) e (t + 3) m (put3 h t 4 i (i + 1))
-- z is 1 if every byte is a field, else c separates them
def splitR (z c p q t m : UInt64) (h : Buf) : Join :=
  if z == 1 then splitE 1099511627776 p q t m h else if p == q then { h := h, t := t, ok := 1 } else if c == 32 then splitB 1099511627776 p q t m h else splitC 1099511627776 c p q t m h
-- the pattern with the text d .. e - 1; it ends before a in v
def patR (s : Mem) (d e : UInt64) : Ans :=
  let r := compile d e (bget s.v 0) (bget s.v 1) s.h s.v
  let z := r.z
  let k := r.ok
  { s := { v := r.v, h := r.h, o := s.o }, e := if k == 1 then 0 else if k == 0 then 7 else 21, k := 0, a := z, b := 0 }
structure Split where
  h : Buf
  b : Buf
  t : UInt64
  ok : UInt64
-- the pieces between the matches of the pattern that ends before z in b; the text is i .. e - 1, the piece begins at a, the search goes on at j. An empty match separates nothing
def splitP : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Split
  | 0, z, i, a, j, e, t, m, b, h => { h := h, b := b, t := t, ok := 0 }
  | n + 1, z, i, a, j, e, t, m, b, h =>
    if !(3 < m - t) then { h := h, b := b, t := t, ok := 0 } else
    if e < j then { h := put3 h t 4 a e, b := b, t := t + 3, ok := 1 } else
    let r := first h z i j e b
    let k := r.k
    let y := r.t
    let x : UInt64 := e + 1 - k
    if k == 0 then { h := put3 h t 4 a e, b := r.b, t := t + 3, ok := 1 } else
    if x == y then splitP n z i a (y + 1) e t m r.b h else splitP n z i y y e (t + 3) m r.b (put3 h t 4 a x)
-- the line is the value k p q now, its fields stand at t .. u - 1
def toLine (v h : Buf) (o : Bytes) (t u k p q : UInt64) : Ans :=
  ok3 { v := bset (bset (bset (bset (bset (bset v 0 u) 2 ((u - t) / 3)) 3 t) 4 p) 5 q) 11 k, h := h, o := o } 1 0 0
-- the text p .. q - 1 in parts, three numbers each; they stand at a .. b - 1 of the answer, and nothing keeps them there. The text c .. d - 1 separates: a pattern if w is 1 or if it is longer than one byte
def partsR (s : Mem) (p q w c d : UInt64) : Ans :=
  if w == 1 || 1 < d - c then
    let r := patR s c d
    let z := r.a
    if r.e != 0 then r else
    let t := bget r.s.v 0
    if p == q then ok3 r.s 0 t t else
    let y := splitP 1099511627776 z p p p q t (bget r.s.v 1) r.s.v r.s.h
    let u := y.t
    if y.ok != 1 then bad { v := y.b, h := y.h, o := r.s.o } 21 else ok3 { v := y.b, h := y.h, o := r.s.o } 0 t u
  else
  let t := bget s.v 0
  let y := splitR (if c == d then 1 else 0) (bget s.h c) p q t (bget s.v 1) s.h
  let u := y.t
  if y.ok == 0 then bad { v := s.v, h := y.h, o := s.o } 21 else ok3 { v := s.v, h := y.h, o := s.o } 0 t u
-- the line is the value k p q
def lineR (s : Mem) (k p q : UInt64) : Ans :=
  let r := textV s 3
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let r := partsR r.s p q 0 a b
  let t := r.a
  let u := r.b
  if r.e != 0 then r else toLine r.s.v r.s.h r.s.o t u k p q
def setF (s : Mem) (n k a b : UInt64) : Ans :=
  if isNeg n == 1 || 65536 < n then bad s 5 else
  if n == 0 then
    let r := asText s k a b
    let p := r.a
    let q := r.b
    if r.e != 0 then r else lineR r.s (if k == 2 then 4 else k) p q
  else
  let r := resizeR s (if bget s.v 2 < n then n else bget s.v 2)
  if r.e != 0 then r else
  let j : UInt64 := bget r.s.v 3 + (n * 3 - 3)
  rebuildR { v := r.s.v, h := put3 r.s.h j k a b, o := r.s.o }
def setNF (s : Mem) (k a b : UInt64) : Ans :=
  let r := asNum s 0 k a b
  let n := r.a
  if r.e != 0 then r else
  if isNeg n == 1 || 65536 < n then bad r.s 5 else
  let r := resizeR r.s n
  if r.e != 0 then r else rebuildR r.s
def setV (s : Mem) (i k a b : UInt64) : Ans := if i != 0 then if bget s.v (i * 3 + 12) == 5 then bad s 1 else ok3 { v := put3 s.v (i * 3 + 12) k a b, h := s.h, o := s.o } 1 0 0 else setNF s k a b
-- the values i .. m - 1 of b: their texts move to t and on; those below c stay. ok is 0 if they reach e
structure Moved where
  b : Buf
  h : Buf
  t : UInt64
  ok : UInt64
def moveV : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Moved
  | 0, i, m, c, e, t, b, h => { b := b, h := h, t := t, ok := 0 }
  | n + 1, i, m, c, e, t, b, h =>
    if !(i < m) then { b := b, h := h, t := t, ok := 1 } else
    let a := bget b (i + 1)
    let d := bget b (i + 2)
    if bget b i < 3 || d ≤ c then moveV n (i + 3) m c e t b h else
    if !(d - a < e - t) then { b := b, h := h, t := t, ok := 0 } else moveV n (i + 3) m c e (t + (d - a)) (bset (bset b (i + 1) t) (i + 2) (t + (d - a))) (again 1099511627776 a d t h)
-- the same for values in h, which have moved to i already
def moveF : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Join
  | 0, i, m, c, e, t, h => { h := h, t := t, ok := 0 }
  | n + 1, i, m, c, e, t, h =>
    if !(i < m) then { h := h, t := t, ok := 1 } else
    let a := bget h (i + 1)
    let d := bget h (i + 2)
    if bget h i < 3 || d ≤ c then moveF n (i + 3) m c e t h else
    if !(d - a < e - t) then { h := h, t := t, ok := 0 } else moveF n (i + 3) m c e (t + (d - a)) (again 1099511627776 a d t (bset (bset h (i + 1) t) (i + 2) (t + (d - a))))
-- only what is still in use moves into the other half: the names, the elements of arrays, the fields and the line. Not while values wait
def tidyUp (s : Mem) : Ans :=
  if bget s.v 0 ≤ bget s.v 9 then ok3 s 0 0 0 else
  let c := bget s.v 7
  let d := bget s.v 8
  let p : UInt64 := if bget s.v 1 == d then d else c
  let e : UInt64 := if p == c then d else bsize s.h
  let r := moveV 1099511627776 12 (bget s.v 10) c e p s.v s.h
  let t := r.t
  if r.ok == 0 then bad { v := r.b, h := r.h, o := s.o } 21 else
  let i := bget r.b 14
  let r := moveV 1099511627776 i (i + bget r.b 13 * 6) c e t r.b r.h
  let t := r.t
  if r.ok == 0 then bad { v := r.b, h := r.h, o := s.o } 21 else
  let f := bget r.b 3
  let g : UInt64 := bget r.b 2 * 3
  let l := bget r.b 4
  let m := bget r.b 5
  if !(g + (m - l) < e - t) then bad { v := r.b, h := r.h, o := s.o } 21 else
  let u : UInt64 := t + g + (m - l)
  let y := moveF 1099511627776 t (t + g) c e u (again 1099511627776 l m (t + g) (again 1099511627776 f (f + g) t r.h))
  let w := y.t
  if y.ok == 0 then bad { v := r.b, h := y.h, o := s.o } 21 else
  ok3 { v := bset (bset (bset (bset (bset (bset r.b 0 w) 1 e) 3 t) 4 (t + g)) 5 u) 9 (w + (e - w) / 2), h := y.h, o := s.o } 0 0 0
-- to the output
def outAt : Nat → Buf → UInt64 → UInt64 → Bytes → Bytes
  | 0, h, i, e, o => o
  | n + 1, h, i, e, o => if i < e then outAt n h (i + 1) e (put o (bget h i)) else o
def outNum : Nat → UInt64 → Bytes → Bytes
  | 0, k, o => o
  | n + 1, k, o => if k < 10 then put o (48 + k) else put (outNum n (k / 10) o) (48 + k % 10)
def outVal (h : Buf) (k a b : UInt64) (o : Bytes) : Bytes := if k == 1 || k == 0 then o else if k == 2 then (if isNeg a == 1 then outNum 20 (0 - a) (put o 45) else outNum 20 a o) else outAt 1099511627776 h a b o
def outName (v h : Buf) (i : UInt64) (o : Bytes) : Bytes := let j : UInt64 := i * 3 + 12; outVal h (bget v j) (bget v (j + 1)) (bget v (j + 2)) o
-- the values that wait: four numbers each, the last one is the place of the next, 0 behind the last
def outList : Nat → Buf → Buf → UInt64 → Bytes → Bytes
  | 0, v, h, j, o => o
  | n + 1, v, h, j, o =>
    if j == 0 then o else
    let o := outVal h (bget h j) (bget h (j + 1)) (bget h (j + 2)) o
    let i := bget h (j + 3)
    if i == 0 then o else outList n v h i (outName v h 4 o)
def waitR (s : Mem) (k a b i : UInt64) : Ans := if hasRoom s.v 4 != 1 then bad s 21 else let t := bget s.v 0; ok3 (heapTo s.v (bset (put3 s.h t k a b) (t + 3) i) s.o (t + 4)) 0 t 0
-- where the text c .. d - 1 is in i .. e - 1, counted from k; 0 if nowhere
def findAt : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, i, e, c, d, k => 0
  | n + 1, h, i, e, c, d, k => if e - i < d - c then 0 else if equalAt h i (i + (d - c)) c d == 1 then k else if i < e then findAt n h (i + 1) e c d (k + 1) else 0
def mapCase : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, g, p, e, t, h => h
  | n + 1, g, p, e, t, h =>
    if p < e then
      let c := bget h p
      mapCase n g (p + 1) e (t + 1) (bset h t (if g == 0 && 65 ≤ c && c ≤ 90 then c + 32 else if g == 1 && 97 ≤ c && c ≤ 122 then c - 32 else c))
    else h
def caseR (s : Mem) (g a b : UInt64) : Ans :=
  let p := bget s.v 0
  let q : UInt64 := p + (b - a)
  if hasRoom s.v (b - a) != 1 then bad s 21 else ok3 (heapTo s.v (mapCase 1099511627776 g a b p s.h) s.o q) 3 p q
