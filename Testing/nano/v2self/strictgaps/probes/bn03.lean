def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let t := bnew; let u := bset t 0 a; bget u 0 + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
