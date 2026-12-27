def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let v1 : UInt64 := rd x 0 ; if rd x (v1 >>> 2) == 3 then put [ ] v0 else [ ]
