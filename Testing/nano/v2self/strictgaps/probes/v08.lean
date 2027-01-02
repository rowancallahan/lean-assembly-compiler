def g (a : UInt64) (b : UInt64) : UInt64 := let v := 1; match a with | 3 => v | 4 => b >>> 1 | y => y
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
