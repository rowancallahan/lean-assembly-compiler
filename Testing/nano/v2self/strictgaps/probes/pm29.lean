def g (a : UInt64) (b : UInt64) : UInt64 := match a, b with | 0, 1 => 1 | _, _ => let v := (match a with | 1 => a | _ => b); if v < 5 then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
