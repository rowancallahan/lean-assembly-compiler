def f (a : UInt64) : UInt64 := let max : UInt64 := a + 2 ; max
def m (x : List UInt8) : List UInt8 := put [] (f (rd x 0))
