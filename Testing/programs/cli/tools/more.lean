-- more [FILE ..]: when it does not write to a terminal: the files one after the other, each with its name between lines of colons; stdin without that.
-- lib: Text Args Files Print Lit
-- stdin: no
-- args: count
-- files: all
-- names: yes
-- status: first
def colons (x : List UInt8) (o : List UInt8) : List UInt8 := put (fill 4096 x 14 58 o) 10
-- p: the name of the file at i; k names are left
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, p, i, o => o
  | n + 1, x, k, p, i, o =>
    if k == 0 then o else
    let q : UInt64 := argEnd (len' x) x p
    go n x (k - 1) (q + 1) (i + 4 + size x i) (copy (len' x) x (i + 4) (i + 4 + size x i) (colons x (put (copy (len' x) x p q (colons x o)) 10)))
def m (x : List UInt8) : List UInt8 :=
  let i : UInt64 := argsEnd x
  if rd x 0 == 1 && isArg 8 x 1 0x2d == 1 then copy (len' x) x (i + 4) (i + 4 + size x i) (put [] 0) else go (len' x) x (rd x 0) 1 i (put [] 0)
