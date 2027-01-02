def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let k : UInt64 := 3; let y := (if a == 1 then 4 else 5) |> h; y + k
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
