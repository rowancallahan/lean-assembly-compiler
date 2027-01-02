def h (_ : List UInt8) (b : UInt64) : UInt64 := b
def g (a b c : UInt64) : UInt64 := a + b
def m (x : List UInt8) : List UInt8 := put [] (h x (rd x 1))
