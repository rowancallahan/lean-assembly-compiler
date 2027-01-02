def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let v1 : UInt64 := if rd x 0 == 0 then 3 else 4 ; put ( put [ ] v0 ) v1
