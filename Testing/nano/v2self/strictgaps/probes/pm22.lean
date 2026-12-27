def g (a : UInt64) (b : UInt64) : UInt64 := match a with | 0 => 1 | n => if (let (c, d) := (a, b); c) < 5 then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
