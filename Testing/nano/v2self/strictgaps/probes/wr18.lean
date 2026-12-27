def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let w := a + (match b with | 1 | 2 => 7 | _ => 8); w + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
