def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; if (if 3 == v then (if 7 == b then 1 else 0) else 0) == 1 then a else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
