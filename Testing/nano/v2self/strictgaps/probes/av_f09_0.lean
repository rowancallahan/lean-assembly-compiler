def m (x : List UInt8) : List UInt8 := let y : UInt64 := rd x 7 ; let z := if rd x 0 == 0 then 1 else (if y == 1 then 2 else rd x 0 + rd x (rd x 1)) ; put [ ] z
