def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z := if rd x 0 == 0 then 1 else rd x (let (a, b) := (y, y) ; a) ; put [ ] z
