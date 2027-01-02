def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let c := 3; match a, c with | 1, 2 => a | _, _ => c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
