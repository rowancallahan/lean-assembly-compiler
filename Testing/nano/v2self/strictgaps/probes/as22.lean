def g (a : UInt64) (b : UInt64) : UInt64 := let v := 2; let u := v + 1; let z : UInt64 := u; z + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
