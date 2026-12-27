def g (a : UInt64) (b : UInt64) : UInt64 := let t := bnew; let t := bpush t a; let t := bpush t b; bsize t
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
