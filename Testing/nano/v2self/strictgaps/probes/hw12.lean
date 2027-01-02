def g (a : UInt64) (b : UInt64) : UInt64 := let v := (if a < b then 3 else 4); if v == 3 then a else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
