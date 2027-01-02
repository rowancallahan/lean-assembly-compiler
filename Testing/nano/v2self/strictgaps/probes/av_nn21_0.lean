def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v : UInt64 := 3; let w := a <<< 2; let (p, q) := (v, 1); if p == 3 then w else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
