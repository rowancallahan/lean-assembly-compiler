def flip2 (a : UInt64) : UInt64 := a + 2
def m (x : List UInt8) : List UInt8 := put [] (flip2 (rd x 0))
