def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => f n x (i + 1) (if rd x i == 0 then a else a + 1)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)
