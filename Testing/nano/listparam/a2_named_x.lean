def w (v : UInt64) (x : List UInt8) : List UInt8 := put x v
def m (x : List UInt8) : List UInt8 := w 65 []
