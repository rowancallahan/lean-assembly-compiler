def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let k := 3; h (match a with | 1 => k | p => p) + (match b with | 2 => k | p => p)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
