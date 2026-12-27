def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := let v1 := 64; let v2 := (if b < a then b >>> 1 else a); v1
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))
