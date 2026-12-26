def d : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, n, k, q => q
  | f + 1, n, k, q => if n < k then q else d f (n - k) k (q + 1)
def m (x : List UInt8) : List UInt8 := put [] (d 300 (rd x 0) (rd x 1) 0)
