def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let v1 := rd x 0 ; let v2 := if v1 >>> 2 == 3 then v1 else 5 ; put (put [] v2) v0
