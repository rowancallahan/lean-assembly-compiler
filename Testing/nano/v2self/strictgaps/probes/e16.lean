def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; if y == (if rd x 0 == 0 then 1 else rd x (y >>> 2)) then put [ ] y else [ ]
