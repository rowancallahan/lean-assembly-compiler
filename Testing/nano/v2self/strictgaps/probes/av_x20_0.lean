def g (a : UInt64) (b : UInt64) : UInt64 := let k : UInt64 := 3; if a < b then a <<< k else b >>> k
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
