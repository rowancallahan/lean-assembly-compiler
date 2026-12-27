def m (x : List UInt8) : List UInt8 := let y := rd x 7 ; if 1 < rd x (y >>> 2) then put [ ] 1 else [ ]
