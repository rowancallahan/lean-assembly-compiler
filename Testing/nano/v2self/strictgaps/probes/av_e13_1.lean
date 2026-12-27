def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z : UInt64 := rd x (if rd x 0 == 0 then 1 else rd x (y >>> 2)) ; put [ ] z
