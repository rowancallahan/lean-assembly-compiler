def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let y := (match a with | 0 => 1 | n => let v := (match n with | 1 => a | _ => n); if v < 5 then 7 else a); y + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
