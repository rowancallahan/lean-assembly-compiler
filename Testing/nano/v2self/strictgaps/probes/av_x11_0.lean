def g (a : UInt64) (b : UInt64) : UInt64 := let y : UInt64 := (let t := a; if t == 1 then 2 else 3); y + 1
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
