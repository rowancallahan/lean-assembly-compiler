def z : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => z n (a / 2 % 7)
def m (x : List UInt8) : List UInt8 := put [] (z 5 (rd x 0))
