def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let k := 3; match a, b with | 1, 2 => k | _, _ => a + b + k
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
