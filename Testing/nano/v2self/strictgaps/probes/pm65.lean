def g (a : UInt64) (b : UInt64) : UInt64 := let v := (match a with | 1 => a | _ => b); let w := (match b with | 0 => (if v < 5 then 7 else a) | _ => 2); w + a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
