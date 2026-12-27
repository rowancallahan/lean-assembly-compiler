def max (a : UInt64) (b : UInt64) : UInt64 := if a < b then b else a
def m (x : List UInt8) : List UInt8 := put [] (max (rd x 0) 3)
