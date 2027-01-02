def g (a : UInt64) (b : UInt64) : UInt64 := let k := 65; let v := 1; (a <<< k) + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
