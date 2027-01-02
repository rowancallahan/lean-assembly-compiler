def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 == (1) then 2 else 3)
