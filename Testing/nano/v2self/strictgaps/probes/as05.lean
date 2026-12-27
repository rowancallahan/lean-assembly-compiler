def g (a : UInt64) (b : UInt64) : UInt64 := let n : Nat := 3; a + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
