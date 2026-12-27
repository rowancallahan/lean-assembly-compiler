def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := let t := (let (p, q) := (1, 2); p); c + t
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
