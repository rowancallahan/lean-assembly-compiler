def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i == rd x (i + 1) then f n x (i + 1) a else f n x (i + 1) (a + 1)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)
