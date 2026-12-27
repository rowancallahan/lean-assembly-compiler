def from (a : UInt64) (b : UInt64) : UInt64 := a + b
def g (a : UInt64) (b : UInt64) : UInt64 := from a b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
