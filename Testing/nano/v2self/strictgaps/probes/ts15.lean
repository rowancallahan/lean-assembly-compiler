def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 7; if (if v == 3 then (if b == 7 then 1 else 0) else 0) == 1 then a else v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
