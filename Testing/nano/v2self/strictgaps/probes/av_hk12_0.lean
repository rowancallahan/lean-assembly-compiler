def g (a : UInt64) (b : UInt64) : UInt64 := let flip : UInt64 := 3; (a <<< flip) + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
