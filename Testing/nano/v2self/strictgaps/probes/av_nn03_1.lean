def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let k : UInt64 := (let t := 4; t); if v == k then a else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
