def m (x : List UInt8) : List UInt8 := let v0 := 1 ; put (put [ ] v0) (match rd x 0 with | 0 => 3 | _ => 4)
