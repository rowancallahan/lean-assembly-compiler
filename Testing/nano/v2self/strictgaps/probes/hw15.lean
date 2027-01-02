def g (a : UInt64) (b : UInt64) : UInt64 := let k := (match a with | 0 => 1 | _ => 2); if k == 1 then a else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
