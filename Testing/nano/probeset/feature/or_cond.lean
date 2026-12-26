def z (a : UInt64) : UInt64 := if a == 1 || a < 5 then 1 else 2
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
