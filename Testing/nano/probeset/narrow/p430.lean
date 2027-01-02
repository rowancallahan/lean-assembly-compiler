def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)
def m (x : List UInt8) : List UInt8 := let r := f (len' x) x 0 0
  put [] r
