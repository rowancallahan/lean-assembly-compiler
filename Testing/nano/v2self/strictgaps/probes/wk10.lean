def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let t := (let c := 3; match c, a with | 1, 2 => a | _, _ => c); t + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
