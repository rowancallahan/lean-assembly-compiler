def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < len x then 2 else 3)
