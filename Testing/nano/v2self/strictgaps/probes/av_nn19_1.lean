def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 3; let w : UInt64 := a <<< 2; if v == 3 then (if v == 4 then w else b) else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
