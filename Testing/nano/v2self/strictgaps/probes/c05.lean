def m (x : List UInt8) : List UInt8 := let v0 := 1 ; if rd x 0 == 0 then (let (a, b) := (rd x 1, rd x 2) ; put [ ] a) else put [ ] v0
