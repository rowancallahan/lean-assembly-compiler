def g (a : UInt64) : UInt64 := let v := 3; match v with | 2 => a | _ => v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
