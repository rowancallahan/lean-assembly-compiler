def h (a : UInt64) : UInt64 := let c : UInt64 := 3; a + c
def g (a : UInt64) (b : UInt64) : UInt64 := let z : UInt64 := h (let q : UInt64 := b; q); z + a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
