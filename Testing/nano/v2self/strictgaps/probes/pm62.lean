def p2 (a : UInt64) (b : UInt64) : UInt64 × UInt64 := (a, b)
def g (a : UInt64) (b : UInt64) : UInt64 := let (p, q) := p2 a b; let v := (match p with | 1 => a | _ => q); if v < 5 then 7 else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
