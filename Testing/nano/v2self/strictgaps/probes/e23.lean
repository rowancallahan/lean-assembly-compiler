def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z := rd x (1 + rd x (y >>> 2)) ; put [ ] z
