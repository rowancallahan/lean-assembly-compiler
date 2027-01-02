def m (x : List UInt8) : List UInt8 := if 1 < 2 then put [ ] (rd x (match rd x 0 with | 0 => 3 | _ => 4)) else [ ]
