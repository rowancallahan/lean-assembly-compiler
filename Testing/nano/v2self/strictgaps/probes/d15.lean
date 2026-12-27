def m (x : List UInt8) : List UInt8 := if 1 < 2 then (if rd x 0 == 1 then put [ ] (rd x (match rd x 0 with | 0 => 3 | _ => 4)) else put [ ] 5) else [ ]
