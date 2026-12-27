def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; let w := a >>> 3; let u := bset t 0 w; bget u 0
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
