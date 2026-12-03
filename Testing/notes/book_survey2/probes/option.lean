def z (a : UInt64) : Option UInt64 := some a
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
