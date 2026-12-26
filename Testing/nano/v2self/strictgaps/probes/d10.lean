def m (x : List UInt8) : List UInt8 := put [ ] (rd x (let (a, b) := (rd x 0, rd x 1) ; a) + 1)
