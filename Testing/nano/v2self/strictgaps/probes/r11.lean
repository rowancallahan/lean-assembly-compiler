def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := let (p, q) := (1, c <<< 3); p + q
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
