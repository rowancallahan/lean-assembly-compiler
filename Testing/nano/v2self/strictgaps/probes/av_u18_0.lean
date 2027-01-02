def g (a : UInt64) (b : UInt64) : UInt64 := let v : UInt64 := 1; match b with | 3 => a | 4 => v | y => y
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
