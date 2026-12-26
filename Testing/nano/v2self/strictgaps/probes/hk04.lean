def g (a : UInt64) (b : UInt64) : UInt64 := let _ := 5 - 7; match a with | 0 => b | _ => a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
