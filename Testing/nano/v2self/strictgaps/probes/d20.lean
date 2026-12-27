def m (x : List UInt8) : List UInt8 := let w := rd x 2 + (1 + rd x (match rd x 0 with | 0 => 3 | _ => 4)) ; put [ ] w
