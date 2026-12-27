def g (a : UInt64) (b : UInt64) : UInt64 := let z : UInt64 := 18446744073709551616; z + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
