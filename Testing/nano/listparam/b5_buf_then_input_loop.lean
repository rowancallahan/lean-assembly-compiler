def g : Nat → UInt64 → List UInt8 → List UInt8 → List UInt8
  | 0, i, q, o => o
  | n + 1, i, q, o => g n (i + 1) q (put o (rd q i))
def m (x : List UInt8) : List UInt8 := g (len' x) 0 x []
