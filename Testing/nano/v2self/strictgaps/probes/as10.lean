def g (a : UInt64) (b : UInt64) : UInt64 := let z : UInt64 := if a < b then let y := 4; y + a else 5; z + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
