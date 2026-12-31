def fill : Nat → UInt64 → UInt64 → Bytes → Bytes
  | 0, i, e, o => o
  | n + 1, i, e, o => if i == e then o else fill n (i + 1) e (put o ((i * 11400714819323198485) >>> 56))
def m (x : List UInt8) : List UInt8 := fill 67108864 0 (rd x 0 ||| (rd x 1 <<< 8) ||| (rd x 2 <<< 16) ||| (rd x 3 <<< 24)) []
