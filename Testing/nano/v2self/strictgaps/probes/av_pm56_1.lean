def g (a : UInt64) (b : UInt64) : UInt64 := let v := (match a with | 1 => a | _ => b); let u : UInt64 := v; if u == 5 then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
