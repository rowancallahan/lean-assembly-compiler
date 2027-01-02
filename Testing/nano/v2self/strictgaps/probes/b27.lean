def m (x : List UInt8) : List UInt8 := let v1 := rd x 0 ; let v0 := 1 ; if v0 + (v1 >>> 2) == 3 then put [ ] v0 else [ ]
