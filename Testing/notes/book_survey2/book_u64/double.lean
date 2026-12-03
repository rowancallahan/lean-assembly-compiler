def double (x : UInt64) : UInt64 := x + x
def m (x : List UInt8) : List UInt8 := put [] (double (rd x 0))
