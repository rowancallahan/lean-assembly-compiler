def m (x : List UInt8) : List UInt8 := if rd x (match rd x 0 with | 0 => 3 | _ => 4) == 3 then put [ ] 1 else [ ]
