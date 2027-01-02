def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | .zero, x, i, a => a
  | .succ n, x, i, a => f n x (i + 1) (a + rd x i)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)
