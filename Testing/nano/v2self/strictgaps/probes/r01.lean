def g (a : UInt64) : UInt64 := match 31 with | 5 => a | p => p
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
