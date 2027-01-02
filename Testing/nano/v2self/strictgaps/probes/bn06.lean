def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; let (p, q) := (bset t 0 a, b); bget p 0 + q
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
