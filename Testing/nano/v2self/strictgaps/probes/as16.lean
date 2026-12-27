def g (a : UInt64) (b : UInt64) : UInt64 := let z : UInt64 := 1; let z : UInt64 := z + a; let z := z + 1; z
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
