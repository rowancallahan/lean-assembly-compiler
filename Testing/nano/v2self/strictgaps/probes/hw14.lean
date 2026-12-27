def g (a : UInt64) (b : UInt64) : UInt64 := match a with | 0 => (let v := 3; if v == 2 then b else v) | _ => b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
