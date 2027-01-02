def g (a : UInt64) (b : UInt64) : UInt64 := let v := 1; match 7 with | 7 => a + v | _ => b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
