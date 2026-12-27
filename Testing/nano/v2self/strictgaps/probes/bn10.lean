def h (t : Buf) : UInt64 := bsize t
def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; let u := t; h u + bsize t
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
