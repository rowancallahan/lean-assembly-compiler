def f : Nat → UInt64 → UInt64 → UInt64
  | 0, _, s => s
  | n + 1, a, s => f n (a + 1) (s + a)
def g (a b c : UInt64) : UInt64 := f 5 a b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
