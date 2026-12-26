def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := match (if a < b then 1 else 2) with | 1 => a | p => p
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
