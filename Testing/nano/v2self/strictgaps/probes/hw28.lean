def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; if v == 2 then a else if v == 3 then b else if 4 == v then a + b else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
