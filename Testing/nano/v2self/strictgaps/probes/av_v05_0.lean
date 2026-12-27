def f : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => let v : UInt64 := 1; match a with | 3 => v | y => f n (y + v)
def g (a : UInt64) (b : UInt64) : UInt64 := f 5 (a + b)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
