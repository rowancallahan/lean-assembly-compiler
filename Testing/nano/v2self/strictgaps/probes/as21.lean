def g (a : UInt64) (b : UInt64) : UInt64 := let v := 2; let z : UInt64 := (if a < b then v else 3); let u := v + 1; z + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
