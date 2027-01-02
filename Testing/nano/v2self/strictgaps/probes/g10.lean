def absurd (a : UInt64) : UInt64 := a + 2
def m (x : List UInt8) : List UInt8 := put [] (absurd (rd x 0))
