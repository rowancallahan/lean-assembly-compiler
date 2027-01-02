def g (a : UInt64) : UInt64 := let v : UInt64 := 0; a * 2 + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
