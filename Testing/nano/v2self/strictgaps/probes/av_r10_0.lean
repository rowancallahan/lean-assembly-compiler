def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := let v1 : UInt64 := 64; let v2 := b + 9; v1
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
