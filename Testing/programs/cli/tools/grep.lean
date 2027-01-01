-- grep [-E|-F] [-c|-l|-q] [-inhHsvwxG] PATTERN [FILE ..], or -e PATTERN or -f FILE once or more instead of PATTERN: the lines with a piece that fits PATTERN: a basic one, with -E an extended one, with -F plain text.
-- lib: Text Args AllOpts Print Say Lit Class Files Pat Read
-- stdin: no
-- args: count
-- files: after ef EFGclqinhHsvwxe:f:
-- names: yes
-- status: last
def flag (x : List UInt8) (c : UInt64) (b : Buf) : UInt64 := flagIn (len' x) c 0 b
-- the pattern in the argument at p, or those behind the patterns that are there; the buffer is empty if it is wrong
def join1 (x : List UInt8) (k f p : UInt64) (b : Buf) : Buf :=
  let h : UInt64 := bsize b
  let r := reads (len' x) x k 0 f 65536 0 2 (h + 1) (h + 2) p (argEnd (len' x) x p) (bpush (bpush (bpush b 7) 6) 6)
  let j := r.i
  if j == 0 then bnew else orElse h r.b
-- all patterns that stand behind -e; a: the options, from the k-th number on
def joined : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, x, k, f, j, a, b => b
  | n + 1, x, k, f, j, a, b =>
    if j < bsize a then
      if bget a j == 101 then
        let b := join1 x k f (bget a (j + 1)) b
        if bsize b == 0 then b else joined n x k f (j + 2) a b
      else joined n x k f (j + 2) a b
    else b
-- what a match must have on both sides: s and t are bits of a place, 0: nothing
def start (s : UInt64) (b : Buf) : Buf := if s == 0 then bpush b 7 else bpush (small s 5 b) 7
def close1 (s t : UInt64) (b : Buf) : Buf :=
  if s == 0 then b else
  let h : UInt64 := bsize b
  after 5 (after h (small t 5 b))
def showName (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 :=
  if p == argsEnd x || isArg 8 x p 0x2d == 1 then say 8 x 0x297475706e692064 (say 8 x 0x7261646e61747328 o) else copy (len' x) x p (argEnd (len' x) x p) o
structure Out where
  b : Buf
  o : List UInt8
  n : UInt64
-- one text i .. e - 1. z: the end of the pattern; w: 0 for the lines without a match; g: 0 prints the lines, 1 only counts them, 2 stops at the first; h: 1 with the name at p; u: 1 with the number k; a: lines so far
def text1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → Out
  | 0, x, z, w, g, h, p, u, i, e, k, a, b, o => { b := b, o := o, n := a }
  | n + 1, x, z, w, g, h, p, u, i, e, k, a, b, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let r := search x z i j b
      let y := r.ok
      if y != w then text1 n x z w g h p u (nextLine j e) e (k + 1) a r.b o else
      if g == 2 then { b := r.b, o := o, n := a + 1 } else
      if g == 1 then text1 n x z w g h p u (nextLine j e) e (k + 1) (a + 1) r.b o else
      let o := if h == 1 then put (showName x p o) 58 else o
      let o := if u == 1 then put (dec 20 x k o) 58 else o
      text1 n x z w g h p u (nextLine j e) e (k + 1) (a + 1) r.b (put (copy (len' x) x i j o) 10)
    else { b := b, o := o, n := a }
-- the files from i on. m: 0 prints lines, 1 the number of lines (-c), 2 the names (-l), 3 nothing (-q); p: the name; a: 1 if a line was found
def all : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, z, w, m, h, p, u, i, a, b, o => put o (1 - a)
  | n + 1, x, z, w, m, h, p, u, i, a, b, o =>
    if i < len x then
      let e : UInt64 := i + 4 + size x i
      let r := text1 (len' x) x z w (if 2 < m then 2 else m) h p u (i + 4) e 1 0 b o
      let c := r.n
      let q : UInt64 := argEnd (len' x) x p + 1
      let a : UInt64 := if c == 0 then a else 1
      if m == 1 then
        let o := if h == 1 then put (showName x p r.o) 58 else r.o
        all n x z w m h q u e a r.b (put (dec 20 x c o) 10) else
      if m == 2 && c != 0 then all n x z w m h q u e a r.b (put (showName x p r.o) 10) else
      all n x z w m h q u e a r.b r.o
    else put o (1 - a)
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := getAll (len' x) x 1 e 0x1ca5308000001e0 0x6000000000 0 bnew
  let p := g.ops
  let a := g.b
  let many : UInt64 := if flag x 101 a == 1 then 1 else flag x 102 a
  if p == 0 || many == 0 && p == e || flag x 69 a == 1 && flag x 70 a == 1 then put [] 2 else
  let k : UInt64 := if flag x 70 a == 1 then 2 else flag x 69 a
  let f := flag x 105 a
  let whole := flag x 120 a
  let word := flag x 119 a
  let s : UInt64 := if whole == 1 then 1 else if word == 1 then 64 else 0
  let t : UInt64 := if whole == 1 then 2 else 128
  let b := start s bnew
  let b := if many == 1 then joined (len' x) x k f 0 a b else join1 x k f p b
  if bsize b == 0 then put [] 2 else
  let b := close1 s t b
  let z := bsize b
  if 65536 < z + 4 then put [] 2 else
  let p : UInt64 := if many == 1 then p else argEnd (len' x) x p + 1
  let h : UInt64 := if flag x 104 a == 1 then 0 else if flag x 72 a == 1 then 1 else if p == e || argEnd (len' x) x p + 1 == e then 0 else 1
  let m : UInt64 := if flag x 113 a == 1 then 3 else if flag x 108 a == 1 then 2 else flag x 99 a
  all (len' x) x z (1 - flag x 118 a) m h p (flag x 110 a) e 0 b []
