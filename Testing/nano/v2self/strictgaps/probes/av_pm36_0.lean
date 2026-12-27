def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := if a < b then (let v : UInt64 := (match a with | 1 => a | _ => b); if v < 5 then 7 else a) else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
