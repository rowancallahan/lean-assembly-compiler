def f : Nat → UInt64 → UInt64 → UInt64
  | 0, a, s => s
  | n + 1, _, s => f n s (s + 1)
def g (a b c : UInt64) : UInt64 := f 5 a b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
