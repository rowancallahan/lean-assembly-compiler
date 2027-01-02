def m (x : List UInt8) : List UInt8 := let v0 := 1 ; if rd x 0 == 0 then (match rd x 1 with | 0 => put [ ] 1 | _ => put [ ] 2) else put [ ] v0
