def g (a : UInt64) (b : UInt64) : UInt64 := let y : UInt64 := a + 1; match y with | 1 => a | p => p + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
