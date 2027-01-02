def z (a : UInt64) : UInt64 := if a != 7 then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
