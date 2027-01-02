def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; let z : UInt64 := if rd x 0 == 0 then rd x (rd x 1 >>> 2) else 1 ; put [ ] z
