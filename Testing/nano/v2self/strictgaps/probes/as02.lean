def f : Nat → UInt64 → UInt64 → UInt64
  | 0, k, a => a
  | n + 1, k, a => let t : UInt64 := a + k; f n (k + 1) (t ^^^ (t >>> 3))
def m (x : List UInt8) : List UInt8 := put (put [] (f 100000 (rd x 0) 1)) (f 100000 1 (rd x 1) >>> 8)
