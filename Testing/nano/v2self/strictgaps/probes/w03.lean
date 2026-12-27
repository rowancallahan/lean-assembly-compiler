def g (a : UInt64) (b : UInt64) : UInt64 := let y : UInt64 := 1; let w := a >>> 3; y + w
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
