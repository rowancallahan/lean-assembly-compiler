def g (a : UInt64) (b : UInt64) : UInt64 := let (t, c) := (bnew, a); bsize t + c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
