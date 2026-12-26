def Lean (a : UInt64) : UInt64 := a + 2
def m (x : List UInt8) : List UInt8 := put [] (Lean (rd x 0))
