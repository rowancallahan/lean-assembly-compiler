def m (x : List UInt8) : List UInt8 := let t := (match len x with | 1 => put [] 1 | _ => []); put t 2
