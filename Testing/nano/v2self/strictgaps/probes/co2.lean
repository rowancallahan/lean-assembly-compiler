def g (a : UInt64) (b : UInt64) : UInt64 := let c := 7; match c with | 0 => 111 | _ => c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
