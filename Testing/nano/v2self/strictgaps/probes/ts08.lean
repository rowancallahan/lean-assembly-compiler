def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; match a, v with | 1, _ => a | _, 2 => b | _, _ => v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
