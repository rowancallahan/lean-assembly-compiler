def m (x : List UInt8) : List UInt8 := put [] ((if len x == 0 then 0 else rd x 0))
