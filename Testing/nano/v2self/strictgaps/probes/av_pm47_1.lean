def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := match a with | 0 => 1 | n => let v := (match n with | 1 => a | _ => n); let u : UInt64 := (match b with | 2 => b | _ => a); if v < u then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
