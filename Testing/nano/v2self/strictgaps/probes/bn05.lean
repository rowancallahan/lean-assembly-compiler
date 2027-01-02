def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; (if a < b then bsize t else bget (bset t 0 b) 0)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
