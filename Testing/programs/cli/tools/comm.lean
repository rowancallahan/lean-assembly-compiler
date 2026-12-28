-- comm [-123] FILE1 FILE2: two sorted files: the lines only in the first, only in the second, in both, in three columns.
-- lib: Text Args Opts Order Files
-- stdin: no
-- args: count
-- files: 2
-- status: first
-- one line in column c; a, b, d are 1 if column 1, 2, 3 is left out
def emit (x : List UInt8) (a b d c i j : UInt64) (o : List UInt8) : List UInt8 :=
  if c == 1 && a == 1 || c == 2 && b == 1 || c == 3 && d == 1 then o else
  let o1 := if 1 < c && a == 0 then put o 9 else o
  let o2 := if 2 < c && b == 0 then put o1 9 else o1
  put (copy (len' x) x i j o2) 10
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, a, b, d, i, e, k, f, o => o
  | n + 1, x, a, b, d, i, e, k, f, o =>
    if !(i < e) && !(k < f) then o else
    let j : UInt64 := lineEnd (len' x) x i e
    let l : UInt64 := lineEnd (len' x) x k f
    let c : UInt64 := if i < e then (if k < f then order (len' x) x i j k l else 0) else 2
    if c == 0 then go n x a b d (nextLine j e) e k f (emit x a b d 1 i j o)
    else if c == 2 then go n x a b d i e (nextLine l f) f (emit x a b d 2 k l o)
    else go n x a b d (nextLine j e) e (nextLine l f) f (emit x a b d 3 i j o)
def flag (x : List UInt8) (q : UInt64) : UInt64 := if (optOf x 0x333231 0 q).val == 0 then 0 else 1
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  if (optOf x 0x333231 0 0).ops != s then put [] 1 else
  let e : UInt64 := s + 4 + size x s
  go (len' x) x (flag x 49) (flag x 50) (flag x 51) (s + 4) e (e + 4) (e + 4 + size x e) (put [] 0)
