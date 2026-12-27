def m (x : List UInt8) : List UInt8 := let y : UInt64 := rd x 7 ; let z := (if rd x 0 == 0 then 1 else y) + rd x (match rd x 0 with | 0 => 3 | _ => 4) ; put [ ] z
