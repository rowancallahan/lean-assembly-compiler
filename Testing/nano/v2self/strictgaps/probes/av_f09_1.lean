def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z : UInt64 := if rd x 0 == 0 then 1 else (if y == 1 then 2 else rd x 0 + rd x (rd x 1)) ; put [ ] z
