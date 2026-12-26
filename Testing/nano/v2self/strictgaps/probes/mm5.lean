def g (a : UInt64) (b : UInt64) : UInt64 := match 2 - 3 + 1, b with | 1, 0 => 111 | _, _ => 222
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
