def f (a b : UInt64) : UInt64 × UInt64 := (a + 1, b)
def g (a b c : UInt64) : UInt64 := match f a b with
  | (p, _) => p + c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
