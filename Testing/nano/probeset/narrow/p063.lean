def g (a b c : UInt64) : UInt64 := if a == 1 then (if b == 2 then 1 else 2) else c
def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)
def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1) (rd x 2))
