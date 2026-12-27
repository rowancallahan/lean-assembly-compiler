def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let v1 := len x ; let v2 := v1 - (v1 >>> 1) ; put ( put [ ] v0 ) v2
