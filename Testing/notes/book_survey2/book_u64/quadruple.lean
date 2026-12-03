def quadruple (x : UInt64) : UInt64 := 2 * x + 2 * x
def m (x : List UInt8) : List UInt8 := put [] (quadruple (rd x 0))
