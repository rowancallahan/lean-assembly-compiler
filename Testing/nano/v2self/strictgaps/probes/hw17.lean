def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; if v == 2 then a else (match v with | 3 => b | _ => v)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
