def m (x : List UInt8) : List UInt8 := let v0 := 1 ; let v1 := match rd x 0 with | 0 => rd x 1 | _ => 4 ; put (put [ ] v0) v1
