def m (x : List UInt8) : List UInt8 := let b := bnew; let b := bset b 0 (rd x 0); put [] (bget b 0)
