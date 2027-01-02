def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; let v1 := rd x 0 ; if (if (v1 >>> 2) == 3 then 3 else v1) == 3 then put [ ] v0 else [ ]
