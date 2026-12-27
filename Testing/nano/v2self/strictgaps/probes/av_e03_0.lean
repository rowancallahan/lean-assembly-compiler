def m (x : List UInt8) : List UInt8 := let y : UInt64 := rd x 7 ; let z := if rd x 0 == 0 then rd x (rd x 1 >>> 2) else 1 ; put [ ] z
