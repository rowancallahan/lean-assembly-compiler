def g (a : UInt64) (b : UInt64) : UInt64 := let c := 7; match c, b with | 0, _ => 111 | _, _ => c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
