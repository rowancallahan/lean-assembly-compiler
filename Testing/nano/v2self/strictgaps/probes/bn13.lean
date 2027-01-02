def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; let u := (let w := bset t 0 a; bget w 0); u + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
