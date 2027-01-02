def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let v := 18446744073709551615; let w : UInt64 := a <<< 1; if v == 18446744073709551615 then w else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
