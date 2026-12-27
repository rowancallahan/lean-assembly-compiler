def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let k : UInt64 := (match a with | 0 => 1 | _ => 2); match k with | 1 => a | _ => b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
