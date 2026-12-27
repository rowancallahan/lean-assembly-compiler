def g (a : UInt64) (b : UInt64) : UInt64 := let k : UInt64 := 3; let _ := a; if a >= b then k else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
