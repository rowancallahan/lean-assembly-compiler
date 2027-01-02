def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; if (if 3 == v then v else 7) == v then a else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
