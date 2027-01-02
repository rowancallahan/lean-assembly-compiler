def m (x : List UInt8) : List UInt8 := let v0 := 1 ; match rd x 0 with | 0 => (match rd x 1 with | 0 => put [ ] 1 | _ => put [ ] 2) | _ => put [ ] v0
