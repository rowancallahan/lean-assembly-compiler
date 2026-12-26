def z (a : UInt64) : UInt64 := a ^^^ 3
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
