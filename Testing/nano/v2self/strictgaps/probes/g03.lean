def flop (a : UInt64) : UInt64 := a + 1
def m (x : List UInt8) : List UInt8 := put [] (flop (rd x 0))
