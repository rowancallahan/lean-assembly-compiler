-- cmp [-s] FILE1 FILE2: where two files differ first.
-- lib: Text Args Opts Print Files
-- stdin: no
-- args: count
-- files: 2
-- names: yes
-- status: first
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
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x73 0 0).ops
  if p == 0 || p == s then put [] 2 else
  let q : UInt64 := argEnd (len' x) x p
  if q + 1 == s then put [] 2 else
  let r : UInt64 := argEnd (len' x) x (q + 1)
  if r + 1 != s then put [] 2 else
  let e : UInt64 := s + 4 + size x s
  let c : UInt64 := differ (len' x) x (s + 4) e (e + 4) (e + 4 + size x e) 0
  if c == 0 then put [] 0 else if c == 1 || (optOf x 0x73 0 115).val != 0 then put [] 1 else
  let o1 := text1 x (copy (len' x) x (q + 1) r (put (copy (len' x) x p q (put [] 1)) 32))
  let o2 := text2 x (dec 20 x (c - 1) o1)
  put (dec 20 x (newlines (len' x) x (s + 4) (s + 4 + (c - 2)) 1) o2) 10
