def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let s := (match a with | 1 => a | _ => b); match s with | 3 => 7 | _ => 8
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
