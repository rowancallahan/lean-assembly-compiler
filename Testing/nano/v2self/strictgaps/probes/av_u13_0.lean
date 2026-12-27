def g (a : UInt64) (b : UInt64) : UInt64 := match a with | 3 => b | y => (let v : UInt64 := 1; match b with | 2 => v | z => z)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
