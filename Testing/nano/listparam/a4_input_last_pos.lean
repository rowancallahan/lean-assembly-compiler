def w (v : UInt64) (o : List UInt8) (q : List UInt8) : List UInt8 := put o (v + rd q 0)
def m (x : List UInt8) : List UInt8 := w 1 [] x
