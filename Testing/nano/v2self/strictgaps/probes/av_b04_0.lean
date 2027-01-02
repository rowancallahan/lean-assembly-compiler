def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; match (rd x 0, rd x 1) with | (a, b) => put ( put [ ] v0 ) a
