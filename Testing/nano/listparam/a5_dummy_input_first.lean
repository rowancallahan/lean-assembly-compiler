def w (q : List UInt8) (v : UInt64) (o : List UInt8) : List UInt8 := put o v
def m (x : List UInt8) : List UInt8 := w x 65 []
