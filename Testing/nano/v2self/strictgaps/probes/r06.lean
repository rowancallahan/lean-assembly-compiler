def g (a : UInt64) : UInt64 := let v := 0; v + (a >>> 8)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
