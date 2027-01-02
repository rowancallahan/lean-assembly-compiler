def m (x : List UInt8) : List UInt8 := let w := (if rd x 1 == 0 then 1 else 2) + rd x (match rd x 0 with | 0 => 3 | _ => 4) ; put [ ] w
