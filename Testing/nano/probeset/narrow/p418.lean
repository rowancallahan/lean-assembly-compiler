def g (a : UInt64) : UInt64 := a + 1
def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => f n x (i + 1) (a + g (rd x i))
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)
