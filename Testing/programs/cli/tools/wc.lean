-- wc [-lwcm] [FILE ..]: the numbers of lines, words and bytes of each file, with its name if files are named, and a
-- total line for more than one. -m is -c (one byte is one character). A word is a run without white space.
-- lib: Text Args Opts Files Print
-- stdin: no
-- args: count
-- files: after = lwmc
-- names: yes
-- status: first
def newlines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then newlines n x (i + 1) e (if rd x i == 10 then a + 1 else a) else a
-- w is 1 inside a word
def wordCount : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, w, a => a
  | n + 1, x, i, e, w, a =>
    if i < e then (if rd x i == 32 || 9 ≤ rd x i && rd x i ≤ 13 then wordCount n x (i + 1) e 0 a else wordCount n x (i + 1) e 1 (a + 1 - w)) else a
-- one number, if it is wanted; f says if it is the first
def col (x : List UInt8) (want f w v : UInt64) (o : List UInt8) : List UInt8 :=
  if want == 0 then o else decPad x v w (if f == 1 then o else put o 32)
-- the wanted numbers: s has 1 for -l, 2 for -w, 4 for -m, 8 for -c
def row (x : List UInt8) (s z l w c : UInt64) (o : List UInt8) : List UInt8 :=
  let o1 := col x (s &&& 1) 1 z l o
  let o2 := col x (s &&& 2) (if s &&& 1 == 0 then 1 else 0) z w o1
  let o3 := col x (s &&& 4) (if s &&& 3 == 0 then 1 else 0) z c o2
  col x (s &&& 8) (if s &&& 7 == 0 then 1 else 0) z c o3
-- the bytes of the files from q on, one for each name from p up to s
def sizes : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, q, s, a => a
  | n + 1, x, p, q, s, a =>
    if p < s then sizes n x (argEnd (len' x) x p + 1) (q + 4 + size x q) s (a + size x q) else a
-- is one of the names from p on `-`?
def dashed : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, s => 0
  | n + 1, x, p, s =>
    if p < s then (if rd x p == 45 && rd x (p + 1) == 0 then 1 else dashed n x (argEnd (len' x) x p + 1) s) else 0
-- the total line, if v is 1
def last (x : List UInt8) (f z v l w c : UInt64) (o : List UInt8) : List UInt8 :=
  if v == 0 then o
  else put (put (put (put (put (put (put (row x f z l w c o) 32) 116) 111) 116) 97) 108) 10
-- a line for each name from p up to s, its file from q on; then the total. An empty name is a file that could not be read
def each : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, s, f, z, v, l, w, c, o => last x f z v l w c o
  | n + 1, x, p, q, s, f, z, v, l, w, c, o =>
    if p < s then
      let k : UInt64 := argEnd (len' x) x p
      let e : UInt64 := q + 4 + size x q
      let a : UInt64 := newlines (len' x) x (q + 4) e 0
      let b : UInt64 := wordCount (len' x) x (q + 4) e 0 0
      let d : UInt64 := e - (q + 4)
      each n x (k + 1) e s f z v (l + a) (w + b) (c + d) (if rd x p == 0 then o else put (copy (len' x) x p k (put (row x f z a b d o) 32)) 10)
    else last x f z v l w c o
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let g := optOf x 0x6d63776c 0 0
  if g.ops == 0 then put [] 1 else
  let l : UInt64 := if (optOf x 0x6d63776c 0 108).val == 0 then 0 else 1
  let w : UInt64 := if (optOf x 0x6d63776c 0 119).val == 0 then 0 else 2
  let h : UInt64 := if (optOf x 0x6d63776c 0 109).val == 0 then 0 else 4
  let c : UInt64 := if (optOf x 0x6d63776c 0 99).val == 0 then 0 else 8
  let f : UInt64 := if l + w + h + c == 0 then 11 else l + w + h + c
  let p : UInt64 := g.ops
  let v : UInt64 := if p < s then (if argEnd (len' x) x p + 1 < s then 1 else 0) else 0
  let t : UInt64 := if p == s then size x s else sizes (len' x) x p s s 0
  let b : UInt64 := if p == s then 7 else if dashed (len' x) x p s == 1 then 7 else 1
  let y : UInt64 := digitCount 20 t
  let z : UInt64 := if (f == 1 || f == 2 || f == 4 || f == 8) && v == 0 then 1 else if y < b then b else y
  if p == s then
    let e : UInt64 := s + 4 + size x s
    put (row x f z (newlines (len' x) x (s + 4) e 0) (wordCount (len' x) x (s + 4) e 0 0) (e - (s + 4)) (put [] 0)) 10
  else each (len' x) x p s s f z v 0 0 0 (put [] 0)
