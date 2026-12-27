def a (a : UInt64) : UInt64 := let a : UInt64 := a + 1; a
def m (x : List UInt8) : List UInt8 := put [] (a (rd x 0))
