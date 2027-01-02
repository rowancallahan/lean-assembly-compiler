def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; let v1 := if rd x 0 == 0 then rd x 1 else 4 ; put ( put [ ] v0 ) v1
