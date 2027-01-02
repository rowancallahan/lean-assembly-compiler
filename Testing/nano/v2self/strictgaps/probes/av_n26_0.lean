def m (x : List UInt8) : List UInt8 := let t : UInt64 := (if len x == 1 then put [] 1 else put [] 2); put t 3
