def g (a : UInt64) (b : UInt64) : UInt64 := let y := (match a with | 0 => 1 | n => n); let v := (match b with | 1 => a | _ => b); if v < 5 then 7 else y
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
