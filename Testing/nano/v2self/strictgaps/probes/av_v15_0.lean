def m (x : List UInt8) : List UInt8 := let v : UInt64 := 1; match rd x 0 with | 3 => put [] v | y => put [] y
