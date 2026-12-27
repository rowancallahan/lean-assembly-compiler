def g (a : UInt64) (b : UInt64) : UInt64 := let v := 1; if a < b then (match a with | 3 => v | y => y) else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
