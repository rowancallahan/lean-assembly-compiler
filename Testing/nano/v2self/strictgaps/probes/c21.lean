def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let w := (match rd x 0 with | 0 => 3 | _ => 4) + rd x 1 ; put (put [ ] w) v0
