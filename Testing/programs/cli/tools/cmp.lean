-- cmp [-l | -s] FILE1 FILE2: where two files differ first; -l: every byte that differs; -s: only the status.
-- The output is what goes to stdout, a 0 byte, what goes to stderr, and the status.
-- lib: Text Args Opts Print Files
-- stdin: no
-- args: count
-- files: 2
-- names: yes
-- status: both
-- 0 if the files are equal, 1 if one is the start of the other, else 2 + how far the first difference is
def differ : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d, k => 0
  | n + 1, x, i, e, j, d, k =>
    if i < e && j < d then (if rd x i == rd x j then differ n x (i + 1) e (j + 1) d (k + 1) else k + 2) else if i < e || j < d then 1 else 0
def newlines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then newlines n x (i + 1) e (if rd x i == 10 then a + 1 else a) else a
-- " differ: char "
def text1 (x : List UInt8) (o : List UInt8) : List UInt8 := put (put (put (put (put (put (put (put (put (put (put (put (put (put o 32) 100) 105) 102) 102) 101) 114) 58) 32) 99) 104) 97) 114) 32
-- ", line "
def text2 (x : List UInt8) (o : List UInt8) : List UInt8 := put (put (put (put (put (put (put o 44) 32) 108) 105) 110) 101) 32
-- a byte in octal
def octal (x : List UInt8) (v : UInt64) (o : List UInt8) : List UInt8 :=
  let o1 := if v < 64 then o else put o (48 + v / 64)
  let o2 := if v < 8 then o1 else put o1 (48 + v / 8 % 8)
  put o2 (48 + v % 8)
-- a line for each place where the bytes from i and from j differ; k is the number of this byte
def listing : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, j, d, k, o => o
  | n + 1, x, i, e, j, d, k, o =>
    if i < e && j < d then
      listing n x (i + 1) e (j + 1) d (k + 1) (if rd x i == rd x j then o else put (octal x (rd x j) (put (octal x (rd x i) (put (dec 20 x k o) 32)) 32)) 10)
    else o
-- "cmp: EOF on NAME", the name being p .. q - 1
def eof (x : List UInt8) (p q : UInt64) (o : List UInt8) : List UInt8 :=
  let o1 := put (put (put (put (put (put (put (put (put (put (put (put o 99) 109) 112) 58) 32) 69) 79) 70) 32) 111) 110) 32
  put (copy (len' x) x p q o1) 10
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let g := optOf x 0x736c 0 115
  let p : UInt64 := g.ops
  if p == 0 || p == s then put (put [] 0) 2 else
  let q : UInt64 := argEnd (len' x) x p
  if q + 1 == s then put (put [] 0) 2 else
  let r : UInt64 := argEnd (len' x) x (q + 1)
  if r + 1 != s then put (put [] 0) 2 else
  let l : UInt64 := (optOf x 0x736c 0 108).val
  if l != 0 && g.val != 0 then put (put [] 0) 2 else
  let e : UInt64 := s + 4 + size x s
  let d : UInt64 := e + 4 + size x e
  let c : UInt64 := differ (len' x) x (s + 4) e (e + 4) d 0
  if c == 0 then put (put [] 0) 0 else
  if g.val != 0 then put (put [] 0) 1 else
  if l != 0 then
    let o1 := put (listing (len' x) x (s + 4) e (e + 4) d 1 []) 0
    let n : UInt64 := size x s
    let k : UInt64 := size x e
    put (if n == k then o1 else if n < k then eof x p q o1 else eof x (q + 1) r o1) 1
  else if c == 1 then
    put (if size x s < size x e then eof x p q (put [] 0) else eof x (q + 1) r (put [] 0)) 1
  else
    let o1 := text1 x (copy (len' x) x (q + 1) r (put (copy (len' x) x p q []) 32))
    let o2 := text2 x (dec 20 x (c - 1) o1)
    put (put (put (dec 20 x (newlines (len' x) x (s + 4) (s + 4 + (c - 2)) 1) o2) 10) 0) 1
