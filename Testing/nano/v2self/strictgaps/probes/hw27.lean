def g (a : UInt64) (b : UInt64) : UInt64 := if a == 3 then (let v := 4; if v == 5 then b else v) else b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
