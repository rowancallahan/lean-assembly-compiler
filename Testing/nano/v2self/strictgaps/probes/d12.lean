def m (x : List UInt8) : List UInt8 := if 3 == rd x (match rd x 0 with | 0 => 3 | _ => 4) then put [ ] 1 else [ ]
