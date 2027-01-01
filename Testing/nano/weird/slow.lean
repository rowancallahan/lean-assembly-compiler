def f : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, a => a
  | n + 1, x, a => f n x (a + 1)
def m (x : List UInt8) : List UInt8 := put [] (f 18446744073709551615 x 0)
