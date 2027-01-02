def g (a _ c : UInt64) : UInt64 := a + c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
