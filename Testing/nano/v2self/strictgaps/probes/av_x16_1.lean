def g (a : UInt64) (b : UInt64) : UInt64 := let y := a <<< 3; let v : UInt64 := 1; y + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
