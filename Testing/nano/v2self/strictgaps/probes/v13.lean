def g (a : UInt64) (b : UInt64) : UInt64 := let v := 1; let (p, q) := (a, 2); match p with | 3 => v | y => y + q
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
