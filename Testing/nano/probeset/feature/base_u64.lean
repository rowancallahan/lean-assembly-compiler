def z (n : UInt64) : UInt64 := n + 1
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
