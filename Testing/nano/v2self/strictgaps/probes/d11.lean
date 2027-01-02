def m (x : List UInt8) : List UInt8 := put [ ] (if 1 < 2 then rd x (let (a, b) := (rd x 0, rd x 1) ; a) else 3)
