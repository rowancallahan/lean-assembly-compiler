def z (a : Int) : Int := a - 1
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
