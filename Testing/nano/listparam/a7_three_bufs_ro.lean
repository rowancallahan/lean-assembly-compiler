def w (q : List UInt8) (a : List UInt8) (b : List UInt8) (c : List UInt8) : List UInt8 := put (put a (rd q 0)) 66
def m (x : List UInt8) : List UInt8 := w x [] [] []
