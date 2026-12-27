-- nano's compiler accepts the pair of a value and a number, but the reference front end has no Lean term for it (stage emit): no theorem
def f (a b : UInt64) : UInt64 := let (x, y) := (b, 1); let k := (a, 3); x
def m (x : List UInt8) : List UInt8 := put [] (f (rd x 0) (rd x 1))
