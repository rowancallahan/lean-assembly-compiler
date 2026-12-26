def w (v : UInt64) (q : List UInt8) (o : List UInt8) : List UInt8 := put o (v + rd q 0)
def m (zz : List UInt8) : List UInt8 := w 1 zz []
