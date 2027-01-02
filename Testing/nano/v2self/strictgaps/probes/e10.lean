def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z := if rd x 0 == 0 then 1 else (if rd x (y >>> 2) == 0 then rd x 1 else 2) ; put [ ] z
