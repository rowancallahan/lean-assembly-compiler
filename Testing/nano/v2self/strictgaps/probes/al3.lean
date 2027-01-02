def max (a : UInt64) (b : UInt64) : UInt64 := a
def m (x : List UInt8) : List UInt8 := put [] (max (rd x 0) (rd x 1))
