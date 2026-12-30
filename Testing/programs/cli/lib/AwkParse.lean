-- awk: words into a tree. A node is four numbers: what it is, and three more, often the places of other nodes
--   1 number a; 2 text a .. b - 1; 3 name a; 4 field a; 5 a = b, c: 0 or 1 + the operation; 6 a++ and the like, b: 1 if before it, c: 1 or -1; 7 a ? b : c; 8 a || b; 9 a && b; 10 !a
--   11 compare a and b, c: < <= == != >= >; 12 a b; 13 calculate a and b, c: + - * / % ^; 14 -a; 15 +a; 16 (a), for a name or a field; 17 the function a with the values b; 18 the pattern a .. b - 1; 19 a fits the pattern b, c: 1 if it must not; 20 a value a and more b; 21 no more; 22 the element of the array a with the key b; 23 is the key b in the array a?
--   30 print a; 42 printf a; 31 a value; 32 a statement a and more b; 33 no more; 34 if a, b, else c; 35 while a, b, and c behind each round; 36 do a while b; 37 break; 38 continue; 39 next; 40 exit; 41 exit a; 43 delete from the array a the key b, 21 for all; 44 for (a in b) c
-- ok: 0 the program is wrong, 1 fine, 3 too large; k is the node, i the word behind it
structure Tree where
  t : Buf
  i : UInt64
  k : UInt64
  ok : UInt64
def node (t : Buf) (i c a b d : UInt64) : Tree :=
  let k := bsize t
  if 2000000 < k then { t := t, i := i, k := 0, ok := 3 } else { t := bpush (bpush (bpush (bpush t c) a) b) d, i := i, k := k, ok := 1 }
def noTree (t : Buf) : Tree := { t := t, i := 0, k := 0, ok := 0 }
def noNl : Nat → UInt64 → Buf → UInt64
  | 0, i, w => i
  | n + 1, i, w => if bget w i == 16 then noNl n (i + 3) w else i
def skipNl (i : UInt64) (w : Buf) : UInt64 := noNl 1099511627776 i w
def isPlace (t : Buf) (k : UInt64) : UInt64 := let c := bget t k; if c == 3 || c == 4 || c == 22 then 1 else 0
-- 1 + the operation of an assignment, 1 for a plain =, 0 for no assignment
def assignCode (c : UInt64) : UInt64 := if c == 71 then 1 else if 37 ≤ c && c ≤ 42 then c - 35 else 0
-- 1 + the comparison
def compareCode (gt c : UInt64) : UInt64 := if c == 62 then 1 else if c == 44 then 2 else if c == 43 then 3 else if c == 46 then 4 else if c == 45 then 5 else if c == 63 && gt == 1 then 6 else 0
def beginsValue (c : UInt64) : UInt64 := if 1 ≤ c && c ≤ 4 || c == 70 || c == 49 || c == 35 || c == 36 then 1 else 0
-- is d a number of values that the function f takes?
def takes (f d : UInt64) : UInt64 := if f == 1 || f == 10 then (if d == 2 || d == 3 then 1 else 0) else if f == 2 || f == 6 then (if d == 2 then 1 else 0) else if f == 7 || f == 8 then (if d == 2 || d == 3 then 1 else 0) else if f == 9 || d == 1 then 1 else 0
-- 1 + the operation at level lv, 0 for none
def rowCode (lv c : UInt64) : UInt64 := if lv == 7 then (if c == 55 then 1 else if c == 56 then 2 else 0) else if lv == 8 then (if c == 57 then 3 else if c == 58 then 4 else if c == 59 then 5 else 0) else 0
-- the last node of a list of values, and one more value before a list
def lastValue (a i : UInt64) (t : Buf) : Tree := let r := node t i 21 0 0 0; let e := r.k; if r.ok != 1 then r else node r.t i 20 a e 1
-- what comes behind a on level lv: 0 nothing, else the node for it
def rowNode (lv c : UInt64) : UInt64 := if lv == 1 then (if c == 34 then 8 else 0) else if lv == 2 then (if c == 33 then 9 else 0) else if lv == 4 then (if c == 69 || c == 65 then 19 else 0) else if lv == 6 then (if beginsValue c == 1 then 12 else 0) else if rowCode lv c != 0 then 13 else 0
def signNode (c : UInt64) : UInt64 := if c == 56 then 14 else if c == 55 then 15 else if c == 61 then 10 else 0
def stepBy (c : UInt64) : UInt64 := if c == 35 then 1 else 18446744073709551615
-- m: 0 a value of level lv; 1 what comes behind the value a on level lv; 2 one or more values with commas; the first node of such a list has their number
-- gt: 1 if > compares; eq: 1 if an assignment may begin here
def valueAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Tree
  | 0, m, gt, eq, lv, a, i, w, t => noTree t
  | n + 1, m, gt, eq, lv, a, i, w, t =>
    let c := bget w i
    if m == 1 && lv == 3 && c == 24 && bget w (i + 3) == 3 then
      let r := lastValue a i t
      let b := r.k
      if r.ok != 1 then r else
      let r := node r.t (i + 6) 23 (bget w (i + 4)) b 0
      let a := r.k
      if r.ok != 1 then r else valueAt n 1 gt 0 3 a (i + 6) w r.t
    else
    if m == 1 then
      let g := rowNode lv c
      if g == 0 then { t := t, i := i, k := a, ok := 1 } else
      let r := valueAt n 0 gt (if lv < 5 then 1 else 0) (lv + 1) 0 (if lv == 6 then i else if lv < 3 then skipNl (i + 3) w else i + 3) w t
      let b := r.k
      let i := r.i
      if r.ok != 1 then r else
      let r := node r.t i g a b (if g == 13 then rowCode lv c - 1 else if c == 65 then 1 else 0)
      let a := r.k
      if r.ok != 1 || lv == 4 then r else valueAt n 1 gt 0 lv a i w r.t
    else
    let l : UInt64 := if m == 2 then 13 else lv
    let d := bget w (i + 3)
    if l == 9 && signNode c == 0 then valueAt n 0 gt eq 10 0 i w t else
    if l == 12 && (c == 1 || c == 2 || c == 3 && d != 51 || c == 5) then node t (i + 3) (if c == 5 then 18 else c) (bget w (i + 1)) (bget w (i + 2)) 0 else
    if l == 12 && c != 70 && c != 49 && c != 4 && c != 3 then noTree t else
    if l == 12 && c == 4 && bget w (i + 1) == 0 && (d != 49 || bget w (i + 6) == 50) then
      let r := node t (if d == 49 then i + 9 else i + 3) 21 0 0 0
      let b := r.k
      let i := r.i
      if r.ok != 1 then r else node r.t i 17 0 b 0
    else if l == 12 && c == 4 && d != 49 then noTree t else
    -- the first value
    let r :=
      if l == 13 then valueAt n 0 gt 1 0 0 i w t else
      if l == 0 then valueAt n 0 gt 1 1 0 i w t else
      if l == 5 then valueAt n 0 gt 1 6 0 i w t else
      if l == 9 then valueAt n 0 gt 0 9 0 (i + 3) w t else
      if l == 10 then valueAt n 0 gt eq 11 0 i w t else
      if l == 11 then valueAt n 0 gt 0 12 0 (if c == 35 || c == 36 then i + 3 else i) w t else
      if l == 12 then
        (if c == 70 then valueAt n 0 gt 0 (if signNode d != 0 then 9 else if d == 35 || d == 36 then 11 else 12) 0 (i + 3) w t else valueAt n 2 1 0 0 0 (if c == 49 then i + 3 else i + 6) w t)
      else valueAt n 0 gt (if eq == 1 || lv < 5 then 1 else 0) (lv + 1) 0 i w t
    let a := r.k
    let j := r.i
    if r.ok != 1 then r else
    let d := bget w j
    if l == 9 then node r.t j (signNode c) a 0 0 else
    if l == 11 && (c == 35 || c == 36) then (if isPlace r.t a == 1 then node r.t j 6 a 1 (stepBy c) else noTree r.t) else
    if l == 11 && isPlace r.t a != 1 then r else
    if l == 11 && (d == 35 || d == 36) then node r.t (j + 3) 6 a 0 (stepBy d) else
    if l == 12 && c == 70 then node r.t j 4 a 0 0 else
    if l == 12 && c == 3 then (if d != 52 then noTree r.t else node r.t (j + 3) 22 (bget w (i + 1)) a 0) else
    if l == 12 && c == 49 then
      let u := bget r.t (a + 1)
      if d == 50 && bget r.t (a + 3) != 1 && bget w (j + 3) == 24 && bget w (j + 6) == 3 then node r.t (j + 9) 23 (bget w (j + 7)) a 0 else
      if d != 50 || bget r.t (a + 3) != 1 then noTree r.t else
      if isPlace r.t u == 1 then node r.t (j + 3) 16 u 0 0 else { t := r.t, i := j + 3, k := u, ok := 1 }
    else if l == 12 then (if d != 50 || takes (bget w (i + 1)) (bget r.t (a + 3)) != 1 then noTree r.t else node r.t (j + 3) 17 (bget w (i + 1)) a 0) else
    if l != 13 && l != 0 && l != 5 && l != 10 && l != 11 then valueAt n 1 gt 0 lv a j w r.t else
    if l == 13 && d != 54 then lastValue a j r.t else
    if l == 0 && d != 67 || l == 5 && compareCode gt d == 0 || l == 10 && d != 60 || l == 11 && (eq != 1 || assignCode d == 0) then r else
    -- the second one
    let r :=
      if l == 13 then valueAt n 2 gt 0 0 0 (skipNl (j + 3) w) w r.t else
      if l == 5 then valueAt n 0 gt 1 6 0 (j + 3) w r.t else
      if l == 10 then valueAt n 0 gt 0 9 0 (j + 3) w r.t else valueAt n 0 gt 1 0 0 (j + 3) w r.t
    let b := r.k
    let j := r.i
    if r.ok != 1 then r else
    if l == 13 then node r.t j 20 a b (bget r.t (b + 3) + 1) else
    if l == 5 then node r.t j 11 a b (compareCode gt d - 1) else
    if l == 10 then node r.t j 13 a b 5 else
    if l == 11 then node r.t j 5 a b (assignCode d - 1) else
    if bget w j != 68 then noTree r.t else
    let r := valueAt n 0 gt 1 0 0 (j + 3) w r.t
    let c := r.k
    let j := r.i
    if r.ok != 1 then r else node r.t j 7 a b c
-- 1 + where the next statement begins, 0 if this one does not end here
def stopAt (i : UInt64) (w : Buf) : UInt64 := let c := bget w i; if c == 53 || c == 16 then i + 4 else if c == 48 then i + 1 else 0
def ended1 (r : Tree) (w : Buf) : Tree :=
  let k := r.k
  let i := r.i
  if r.ok != 1 then r else
  let j := stopAt i w
  if j == 0 then noTree r.t else { t := r.t, i := j - 1, k := k, ok := 1 }
-- the values behind `print`, with or without ( )
def printAt (n : Nat) (i : UInt64) (w t : Buf) : Tree :=
  if stopAt i w != 0 then node t i 21 0 0 0 else
  if bget w i != 49 then valueAt n 2 0 0 0 0 i w t else
  let r := valueAt n 2 1 0 0 0 (i + 3) w t
  let k := r.k
  let j := r.i
  if r.ok == 1 && bget w j == 50 && bget r.t (k + 3) != 1 && bget w (j + 3) != 24 then { t := r.t, i := j + 3, k := k, ok := 1 } else
  if r.ok == 3 then r else valueAt n 2 0 0 0 0 i w r.t
-- `delete a` and `delete a[b]`, from the name on
def deleteAt (n : Nat) (i : UInt64) (w t : Buf) : Tree :=
  let a := bget w (i + 1)
  if bget w i != 3 then noTree t else
  if bget w (i + 3) != 51 then
    let r := node t (i + 3) 21 0 0 0
    let k := r.k
    if r.ok != 1 then r else node r.t (i + 3) 43 a k 0
  else
  let r := valueAt n 2 1 0 0 0 (i + 6) w t
  let k := r.k
  let j := r.i
  if r.ok != 1 then r else if bget w j != 52 then noTree r.t else node r.t (j + 3) 43 a k 0
def simpleS (n : Nat) (i : UInt64) (w t : Buf) : Tree :=
  if bget w i == 29 then deleteAt n (i + 3) w t else
  if bget w i == 30 || bget w i == 31 then
    let g : UInt64 := if bget w i == 31 then 42 else 30
    let r := printAt n (i + 3) w t
    let k := r.k
    let i := r.i
    if r.ok != 1 then r else if g == 42 && bget r.t k == 21 then noTree r.t else node r.t i g k 0 0
  else
  let r := valueAt n 0 1 1 0 0 i w t
  let k := r.k
  let i := r.i
  if r.ok != 1 then r else node r.t i 31 k 0 0
-- behind a value or a statement the word c must stand
def closed (r : Tree) (c : UInt64) (w : Buf) : Tree :=
  let k := r.k
  let i := r.i
  if r.ok != 1 then r else if bget w i == c then { t := r.t, i := i + 3, k := k, ok := 1 } else noTree r.t
def parens (n : Nat) (i : UInt64) (w t : Buf) : Tree := if bget w i != 49 then noTree t else closed (valueAt n 0 1 1 0 0 (i + 3) w t) 50 w
-- the three parts in the head of a `for`
def firstPart (n : Nat) (i : UInt64) (w t : Buf) : Tree := if bget w i == 53 then node t (i + 3) 33 0 0 0 else closed (simpleS n i w t) 53 w
def testPart (n : Nat) (i : UInt64) (w t : Buf) : Tree := if bget w i == 53 then node t (i + 3) 1 1 0 0 else closed (valueAt n 0 1 1 0 0 i w t) 53 w
def stepPart (n : Nat) (i : UInt64) (w t : Buf) : Tree := if bget w i == 50 then node t (i + 3) 33 0 0 0 else closed (simpleS n i w t) 50 w
def overStop (i : UInt64) (w : Buf) : UInt64 := let j := skipNl i w; if bget w j == 53 then skipNl (j + 3) w else j
-- the head of a `for`, from behind the ( on: its parts a; c; s in a node of their own
def head1 (n : Nat) (i : UInt64) (w t : Buf) : Tree :=
  let r := firstPart n i w t
  let a := r.k
  let i := r.i
  if r.ok != 1 then r else
  let r := testPart n (skipNl i w) w r.t
  let c := r.k
  let i := r.i
  if r.ok != 1 then r else
  let r := stepPart n (skipNl i w) w r.t
  let s := r.k
  let i := r.i
  if r.ok != 1 then r else node r.t i 0 a c s
-- a; while (c) { b; s }, with a, c, s from the node k
def forNode (t : Buf) (i k b : UInt64) : Tree :=
  let r := node t i 35 (bget t (k + 2)) b (bget t (k + 3))
  let l := r.k
  if r.ok != 1 then r else
  let r := node r.t i 33 0 0 0
  let e := r.k
  if r.ok != 1 then r else
  let r := node r.t i 32 l e 0
  let q := r.k
  if r.ok != 1 then r else node r.t i 32 (bget r.t (k + 1)) q 0
-- a node with an empty statement as its last part
def withNone (t : Buf) (i c a b : UInt64) : Tree := let r := node t i 33 0 0 0; let e := r.k; if r.ok != 1 then r else node r.t i c a b e
-- statements that have no other statement in them
def shortAt (n : Nat) (g o i : UInt64) (w t : Buf) : Tree :=
  let c := bget w i
  if c == 53 then node t (i + 3) 33 0 0 0 else
  if c == 25 || c == 26 then (if o == 1 then ended1 (node t (i + 3) (c + 12) 0 0 0) w else noTree t) else
  if c == 27 then (if g == 1 then ended1 (node t (i + 3) 39 0 0 0) w else noTree t) else
  if c != 28 then ended1 (simpleS n i w t) w else
  if stopAt (i + 3) w != 0 then ended1 (node t (i + 3) 40 0 0 0) w else
  let r := valueAt n 0 1 1 0 0 (i + 3) w t
  let a := r.k
  let i := r.i
  if r.ok != 1 then r else ended1 (node r.t i 41 a 0 0) w
-- 1 if `for (a in b)` stands here
def isIn4 (i : UInt64) (w : Buf) : UInt64 := if bget w (i + 3) == 49 && bget w (i + 6) == 3 && bget w (i + 9) == 24 && bget w (i + 12) == 3 && bget w (i + 15) == 50 then 1 else 0
-- m: 0 one statement; 1 statements up to the }; g: 1 if `next` is allowed; o: 1 inside a loop
def stmtsAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Tree
  | 0, m, g, o, i, w, t => noTree t
  | n + 1, m, g, o, i, w, t =>
    let i := if m == 1 then skipNl i w else i
    let c : UInt64 := if m == 1 then 0 else bget w i
    if m == 1 && bget w i == 48 then node t (i + 3) 33 0 0 0 else
    if c == 47 then stmtsAt n 1 g o (i + 3) w t else
    if m != 1 && c != 19 && c != 21 && c != 22 && c != 23 then shortAt n g o i w t else
    if c == 23 && bget w (i + 3) != 49 then noTree t else
    if c == 23 && isIn4 i w == 1 then
      let a := bget w (i + 7)
      let b := bget w (i + 13)
      let r := stmtsAt n 0 g 1 (skipNl (i + 18) w) w t
      let s := r.k
      let j := r.i
      if r.ok != 1 then r else node r.t j 44 a b s
    else
    let r := if m == 1 then stmtsAt n 0 g o i w t else if c == 22 then stmtsAt n 0 g 1 (skipNl (i + 3) w) w t else if c == 23 then head1 n (i + 6) w t else parens n (i + 3) w t
    let a := r.k
    let i := r.i
    if r.ok != 1 then r else
    if c == 22 then
      let j := overStop i w
      if bget w j != 21 then noTree r.t else
      let r := parens n (j + 3) w r.t
      let b := r.k
      let i := r.i
      if r.ok != 1 then r else ended1 (node r.t i 36 a b 0) w
    else
    let r := if m == 1 then stmtsAt n 1 g o i w r.t else stmtsAt n 0 g (if c == 19 then o else 1) (skipNl i w) w r.t
    let b := r.k
    let i := r.i
    if r.ok != 1 then r else
    if m == 1 then node r.t i 32 a b 0 else
    if c == 21 then withNone r.t i 35 a b else
    if c == 23 then forNode r.t i a b else
    let j := overStop i w
    if bget w j != 20 then withNone r.t i 34 a b else
    let r := stmtsAt n 0 g o (skipNl (j + 3) w) w r.t
    let e := r.k
    let i := r.i
    if r.ok != 1 then r else node r.t i 34 a b e
-- the action of a rule; without one the line is printed
def actionP (n : Nat) (g i : UInt64) (w t : Buf) : Tree :=
  if bget w i == 47 then stmtsAt n 0 g 0 i w t else
  if g != 1 then noTree t else
  let j : UInt64 := if bget w i == 0 then i + 1 else if stopAt i w != 0 && bget w (stopAt i w - 1) != 48 then stopAt i w else 0
  if j == 0 then noTree t else
  let r := node t i 21 0 0 0
  let k := r.k
  if r.ok != 1 then r else node r.t (j - 1) 30 k 0 0
-- the rules, four numbers each: 1 BEGIN, 2 END, 3 always, 4 if a, 5 from a to b; a; b; the action
structure Rules where
  t : Buf
  l : Buf
  ok : UInt64
def rulesOf : Nat → UInt64 → Buf → Buf → Buf → Rules
  | 0, i, w, t, l => { t := t, l := l, ok := 0 }
  | n + 1, i, w, t, l =>
    let c := bget w i
    if c == 0 then { t := t, l := l, ok := 1 } else
    if c == 16 || c == 53 then rulesOf n (i + 3) w t l else
    if 2000000 < bsize l then { t := t, l := l, ok := 3 } else
    if c == 17 || c == 18 || c == 47 then
      let r := actionP n (if c == 47 then 1 else 0) (if c == 47 then i else i + 3) w t
      let k := r.k
      let i := r.i
      let o := r.ok
      if o != 1 then { t := r.t, l := l, ok := o } else rulesOf n i w r.t (bpush (bpush (bpush (bpush l (if c == 47 then 3 else c - 16)) 0) 0) k)
    else
    let r := valueAt n 0 1 1 0 0 i w t
    let a := r.k
    let i := r.i
    let o := r.ok
    if o != 1 then { t := r.t, l := l, ok := o } else
    if bget w i != 54 then
      let r := actionP n 1 i w r.t
      let k := r.k
      let i := r.i
      let o := r.ok
      if o != 1 then { t := r.t, l := l, ok := o } else rulesOf n i w r.t (bpush (bpush (bpush (bpush l 4) a) 0) k)
    else
    let r := valueAt n 0 1 1 0 0 (skipNl (i + 3) w) w r.t
    let b := r.k
    let i := r.i
    let o := r.ok
    if o != 1 then { t := r.t, l := l, ok := o } else
    let r := actionP n 1 i w r.t
    let k := r.k
    let i := r.i
    let o := r.ok
    if o != 1 then { t := r.t, l := l, ok := o } else rulesOf n i w r.t (bpush (bpush (bpush (bpush l 5) a) b) k)
