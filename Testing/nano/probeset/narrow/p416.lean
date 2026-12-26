def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if i < len x then f n x (i + 1) (a + rd x i) else f n x (i + 1) a
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)
