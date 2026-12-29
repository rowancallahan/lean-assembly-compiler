def id0 (a : UInt64) : UInt64 := a + 0
def id1 (a : UInt64) : UInt64 := a
def g (b : UInt64) : UInt64 := let y := id1 (let s : UInt64 := b + 1; s); y
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
