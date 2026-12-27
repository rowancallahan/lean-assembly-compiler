def h (a : UInt64) : Buf := let t := bnew; t
def g (a : UInt64) (b : UInt64) : UInt64 := bsize (h a)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
