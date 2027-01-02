def z (a : UInt64) : UInt64 := if a ^^^ 9223372036854775808 < 5 ^^^ 9223372036854775808 then 1 else 2
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
