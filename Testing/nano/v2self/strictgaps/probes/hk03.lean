def g (a : UInt64) (b : UInt64) : UInt64 := let _ := 3; let k := 4; (a >>> k) + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
