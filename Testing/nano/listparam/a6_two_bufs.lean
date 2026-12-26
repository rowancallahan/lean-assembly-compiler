def w (q : List UInt8) (a : List UInt8) (b : List UInt8) : List UInt8 × List UInt8 := (put a 65, put b 66)
def m (x : List UInt8) : List UInt8 := let (c, d) := w x [] []; put (put c 67) 68
