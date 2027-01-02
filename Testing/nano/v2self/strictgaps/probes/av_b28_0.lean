def m (x : List UInt8) : List UInt8 := let v1 : UInt64 := rd x 0 ; let v0 := 1 ; if (v1 >>> 2) + v0 == 3 then put [ ] v0 else [ ]
