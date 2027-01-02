def f (flip : UInt64) : UInt64 := flip + 1
def m (x : List UInt8) : List UInt8 := let id := f (rd x 0) ; put [] id
