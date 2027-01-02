def g (a : UInt64) (b : UInt64) : UInt64 := let v := 1; let t := bnew; let k := 2; (bget (bset t 0 a) 0 <<< k) + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
