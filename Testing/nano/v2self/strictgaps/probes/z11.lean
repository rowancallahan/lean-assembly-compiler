def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let t := (match a with | 1 => 2 | _ => 3); let u := (match b with | 1 => 5 | _ => 4); u + t + a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
