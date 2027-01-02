def m (x : List UInt8) : List UInt8 := let v0 := 1 ; if rd x 0 == 0 then (let a := rd x 1 ; put [ ] a) else put [ ] v0
