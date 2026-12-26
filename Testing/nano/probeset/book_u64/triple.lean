def triple (x : UInt64) : UInt64 := 3 * x
def m (x : List UInt8) : List UInt8 := put [] (triple (rd x 0))
