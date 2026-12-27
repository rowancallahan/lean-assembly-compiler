def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z := if rd x 0 == 0 then (if y == 1 then 1 else 2) else rd x (y >>> 2) ; put [ ] z
