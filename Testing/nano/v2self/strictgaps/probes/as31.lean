def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let z : UInt64 := 5; if a < b then v else z
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
