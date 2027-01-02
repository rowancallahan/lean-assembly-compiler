def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let y := (match a, v with | 1, 2 => 5 | _, _ => 6); y + v
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
