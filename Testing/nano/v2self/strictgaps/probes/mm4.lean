def g (a : UInt64) (b : UInt64) : UInt64 := match 18446744073709551615 + 1, b with | 0, 0 => 111 | _, _ => 222
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
