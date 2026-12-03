def z (a : UInt64) : Bool := a == 1
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
