def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; if rd x (match rd x 0 with | 0 => 3 | _ => 4) == 2 then put [ ] v0 else [ ]
