def g (a : UInt64) (b : UInt64) : UInt64 := let (p, q) := (3, 4); if p == 3 then a else q
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
