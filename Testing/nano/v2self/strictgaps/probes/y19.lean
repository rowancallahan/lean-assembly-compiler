def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let y := (let k := 3; a <<< k); let j := 4; (y >>> j) + j
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
