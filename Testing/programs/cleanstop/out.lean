def fill : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if e == i then o else fill n x (i + 1) e (put o 90)
def m (x : List UInt8) : List UInt8 :=
  fill 4194304 x 0 (rd x 0 ||| (rd x 1 <<< 8) ||| (rd x 2 <<< 16)) []
