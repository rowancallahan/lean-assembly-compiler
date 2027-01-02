def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := let k := 3; let y := (match a with | 1 => 5 | p => p); let z := (match y with | 1 => 5 | p => p); z + k
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
