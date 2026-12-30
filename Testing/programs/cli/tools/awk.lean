-- awk [-F SEP] [-v NAME=TEXT ..] PROGRAM [FILE ..]
-- lib: Text Args AllOpts Say Files Lit Class Pat Read ReadIn First Whole Heap AwkText AwkPat AwkWords AwkParse AwkRun AwkTable AwkFind AwkForm AwkEval AwkReason
-- stdin: no
-- args: count
-- files: after - F:v:
-- names: yes
-- status: reason
-- does the rule at j run for this line? The answer is a, 1 or 0
def applies1 (j : UInt64) (t l : Buf) (s : Mem) : Ans :=
  let c := bget l j
  if c < 3 then ok3 s 2 0 0 else if c == 3 then ok3 s 2 1 0 else
  let i : UInt64 := bget s.v 10 + j / 4
  let r := if c == 5 && bget s.v i == 1 then ok3 s 2 1 0 else evalR 1099511627776 0 (bget l (j + 1)) t s
  let d := r.k
  let a := r.a
  let b := r.b
  if r.e != 0 then r else
  let q := isTrue1 r.s.h d a b
  if c == 4 || q != 1 then ok3 r.s 2 q 0 else
  let r := evalR 1099511627776 0 (bget l (j + 2)) t r.s
  let d := r.k
  let a := r.a
  let b := r.b
  if r.e != 0 then r else ok3 (setCell r.s i (1 - isTrue1 r.s.h d a b)) 2 1 0
-- the rules from j on for one line. The answer is as in `evalR`
def ruleLoop : Nat → UInt64 → Buf → Buf → Mem → Ans
  | 0, j, t, l, s => bad s 8
  | n + 1, j, t, l, s =>
    if !(j < bsize l) then ok3 s 0 0 0 else
    let r := applies1 j t l s
    let a := r.a
    if r.e != 0 then r else if a != 1 then ruleLoop n (j + 4) t l r.s else
    let r := evalR 1099511627776 5 (bget l (j + 3)) t r.s
    let f := r.k
    if r.e != 0 || f == 4 then r else if f == 3 then ok3 r.s 0 0 0 else ruleLoop n (j + 4) t l r.s
-- the rules of the kind c, 1 BEGIN, 2 END
def blockLoop : Nat → UInt64 → UInt64 → Buf → Buf → Mem → Ans
  | 0, c, j, t, l, s => bad s 8
  | n + 1, c, j, t, l, s =>
    if !(j < bsize l) then ok3 s 0 0 0 else
    if bget l j != c then blockLoop n c (j + 4) t l s else
    let r := evalR 1099511627776 5 (bget l (j + 3)) t s
    let f := r.k
    if r.e != 0 || f == 4 then r else blockLoop n c (j + 4) t l r.s
-- one more in the variable k
def count1 (s : Mem) (k : UInt64) : Ans :=
  let r := placeNum s 1 k 0
  let a := r.a
  if r.e != 0 then r else
  let r := calcR r.s 0 a 1
  let a := r.a
  if r.e != 0 then r else setV r.s k 2 a 0
-- the bytes i .. j - 1 of the input are a new text p .. q - 1
def loadR (x : List UInt8) (i j : UInt64) (s : Mem) : Ans :=
  let r := tidyUp s
  if r.e != 0 then r else
  let p := bget r.s.v 0
  let q : UInt64 := p + (j - i)
  if hasRoom r.s.v (j - i) != 1 then bad r.s 21 else ok3 (heapTo r.s.v (loadAt 1099511627776 x i j p r.s.h) r.s.o q) 4 p q
-- the bytes i .. j - 1 are the next line
def nextR (x : List UInt8) (i j : UInt64) (s : Mem) : Ans :=
  let r := loadR x i j s
  let p := r.a
  let q := r.b
  if r.e != 0 then r else
  let r := lineR r.s 4 p q
  if r.e != 0 then r else
  let r := count1 r.s 1
  if r.e != 0 then r else count1 r.s 2
-- the lines from i on in the bytes up to e
def lineLoop : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf → Mem → Ans
  | 0, x, i, e, t, l, s => bad s 8
  | n + 1, x, i, e, t, l, s =>
    if !(i < e) then ok3 s 0 0 0 else
    let j := lineEnd (len' x) x i e
    let r := nextR x i j s
    if r.e != 0 then r else
    let r := ruleLoop 1099511627776 0 t l r.s
    let f := r.k
    if r.e != 0 || f == 4 then r else lineLoop n x (nextLine j e) e t l r.s
-- the name of the file is i .. j - 1; its lines are counted from 1 again
def fileR (x : List UInt8) (i j : UInt64) (s : Mem) : Ans :=
  let r := loadR x i j s
  let p := r.a
  let q := r.b
  if r.e != 0 then r else ok3 { v := put3 (put3 r.s.v 33 4 p q) 18 2 0 0, h := r.s.h, o := r.s.o } 0 0 0
-- the files from f on; their names are the arguments from i up to e; d is 1 for the one file without a name
def fileLoop : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Mem → Ans
  | 0, x, d, i, e, f, t, l, s => bad s 8
  | n + 1, x, d, i, e, f, t, l, s =>
    if !(f < len x) || !(i < e) && d == 0 then ok3 s 0 0 0 else
    let j : UInt64 := if d == 1 then i else argEnd (len' x) x i
    let r := fileR x i j s
    if r.e != 0 then r else
    let g : UInt64 := f + 4 + size x f
    let r := lineLoop 1099511627776 x (f + 4) g t l r.s
    let c := r.k
    if r.e != 0 || c == 4 then r else fileLoop n x 0 (j + 1) e g t l r.s
-- 1 if there is a rule that is no BEGIN
def reads1 : Nat → UInt64 → Buf → UInt64
  | 0, j, l => 0
  | n + 1, j, l => if j < bsize l then (if bget l j == 1 then reads1 n (j + 4) l else 1) else 0
def zerosN : Nat → UInt64 → Buf → Buf
  | 0, k, b => b
  | n + 1, k, b => if k == 0 then b else zerosN n (k - 1) (bpush b 0)
def equalSign : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && bget h i != 61 then equalSign n h (i + 1) e else i
-- the values of the options: -v NAME=TEXT and -F SEP. k is the next option in a, v the values of the names
structure Start where
  h : Buf
  t : UInt64
  v : Buf
  nm : Buf
  ok : UInt64
def startV : Nat → List UInt8 → UInt64 → Buf → Buf → UInt64 → Buf → Buf → Start
  | 0, x, k, a, h, t, v, nm => { h := h, t := t, v := v, nm := nm, ok := 0 }
  | n + 1, x, k, a, h, t, v, nm =>
    if !(k < bsize a) then { h := h, t := t, v := v, nm := nm, ok := 1 } else
    let i := bget a (k + 1)
    let j := argEnd (len' x) x i
    let e : UInt64 := t + (j - i)
    if bsize h ≤ e || 2000000 < bsize nm then { h := h, t := t, v := v, nm := nm, ok := 3 } else
    let h := loadAt 1099511627776 x i j t h
    let f := bget a k
    let p := if f == 70 then t else equalSign 1099511627776 h t e
    let c := if f == 70 then 103 else nameCode h t p
    if f != 70 && (p == e || p == t || nameEnd 1099511627776 h t p != p || isDig (bget h t) == 1 || c != 0 && c < 101) then { h := h, t := t, v := v, nm := nm, ok := 0 } else
    let r := unquote 1099511627776 0 (if f == 70 then t else p + 1) e e h
    let o := r.ok
    let u := r.t
    if o != 1 then { h := r.h, t := u, v := v, nm := nm, ok := o } else
    if c != 0 then startV n x (k + 2) a r.h u (put3 v (c * 3 - 288) (if f == 70 then 3 else 4) e u) nm else
    let q := nameAt 1099511627776 r.h t p 0 nm
    if q < bsize nm then startV n x (k + 2) a r.h u (put3 v (q / 2 * 3 + 48) 4 e u) nm else
    startV n x (k + 2) a r.h u (bpush (bpush (bpush v 4) e) u) (bpush (bpush nm t) p)
-- the answer: the text, 1 if it is a reason, the status
def why (x : List UInt8) (e a b : UInt64) (h : Buf) : List UInt8 :=
  let o := say 8 x 138419074913 []
  let o := if e == 2 || e == 3 then outAt 1099511627776 h a b o else o
  put (put (put (reason x e o) 10) 1) 2
def answerR (x : List UInt8) (r : Ans) : List UInt8 :=
  let e := r.e
  let a := r.a
  let b := r.b
  if e != 0 then why x e a b r.s.h else
  let k := bget r.s.v 6
  put (put r.s.o 0) k
def wholeR (x : List UInt8) (d i e : UInt64) (t l : Buf) (s : Mem) : Ans :=
  let r := blockLoop 1099511627776 1 0 t l s
  let f := r.k
  if r.e != 0 then r else
  if f != 4 && reads1 1099511627776 0 l == 0 then r else
  let r := if f == 4 then r else fileLoop 1099511627776 x d i e e t l r.s
  if r.e != 0 then r else blockLoop 1099511627776 2 0 t l r.s
def failed (ok : UInt64) : UInt64 := if ok == 0 then 1 else if ok == 2 then 20 else 21
def push3 (b : Buf) (k a c : UInt64) : Buf := bpush (bpush (bpush b k) a) c
-- the values that awk's own names begin with; the texts are the first 7 of h: a blank, a newline, 28, %.6g
def ownV (v : Buf) : Buf :=
  let v := push3 (push3 (push3 (push3 (push3 (push3 v 0 0 0) 2 0 0) 2 0 0) 3 0 1) 3 0 1) 3 1 2
  push3 (push3 (push3 (push3 (push3 (push3 v 3 2 3) 1 0 0) 2 0 0) 2 0 0) 3 3 7) 3 3 7
def ownH (h : Buf) : Buf := bset (bset (bset (bset (bset (bset (bset h 0 32) 1 10) 2 28) 3 37) 4 46) 5 54) 6 103
-- the state at the start: the names and the constants are there, r rules, no elements (room for 50000), constants up to u, and no patterns yet (`compile`)
def stateV (v : Buf) (r u z : UInt64) : Buf :=
  let g := bsize v
  let c : UInt64 := u + (z - u) / 2
  bpush (zerosN 1099511627776 (r + 300000) (bset (bset (bset (bset (bset (bset (bset (bset v 0 u) 1 c) 7 u) 8 c) 9 (u + (c - u) / 2)) 10 g) 11 4) 14 (g + r))) 0
-- the arguments are in front of e, the options with their values in a, the program at p
def start1 (x : List UInt8) (e p : UInt64) (a : Buf) : List UInt8 :=
  let i := argEnd (len' x) x p
  let j : UInt64 := 7 + (i - p)
  if 2000000 ≤ j then why x 21 0 0 bnew else
  let r := words3 1099511627776 7 j j (loadAt 1099511627776 x p i 7 (ownH (zerosN 1099511627776 2000000 bnew))) bnew bnew (bpush bnew 0)
  let k := r.ok
  let u := r.t
  if k != 1 then why x (failed k) 0 0 bnew else
  let y := rulesOf 1099511627776 0 r.w bnew bnew
  let k := y.ok
  if k != 1 then why x (failed k) 0 0 bnew else
  let q := startV 1099511627776 x 0 a r.h u (zerosN 1099511627776 (bsize r.nm / 2 * 3) (ownV (zerosN 1099511627776 12 bnew))) r.nm
  let k := q.ok
  let u := q.t
  if k != 1 then why x (failed k) 0 0 bnew else
  answerR x (wholeR x (if i + 1 < e then 0 else 1) (i + 1) e y.t y.l { v := stateV q.v (bsize y.l / 4) u 2000000, h := q.h, o := [] })
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := getAll (len' x) x 1 e 0 0x40000000000040 0 bnew
  let p := g.ops
  if p == 0 || p == e then why x 1 0 0 bnew else start1 x e p g.b
