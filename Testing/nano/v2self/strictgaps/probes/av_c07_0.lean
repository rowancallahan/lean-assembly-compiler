def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; if rd x 0 == 0 then put [ ] v0 else (match rd x 1 with | 0 => put [ ] 1 | _ => put [ ] 2)
