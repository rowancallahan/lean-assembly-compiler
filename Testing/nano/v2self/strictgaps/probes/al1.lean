def true (a : UInt64) : UInt64 := a + 1
def m (x : List UInt8) : List UInt8 := let k := true (rd x 0); put [] k
