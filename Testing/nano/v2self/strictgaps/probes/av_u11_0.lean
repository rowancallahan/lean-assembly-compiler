def g (a : UInt64) (b : UInt64) : UInt64 := let v : UInt64 := 3; if 2 == v then a else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
