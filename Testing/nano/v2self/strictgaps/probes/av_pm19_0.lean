def f : Nat → UInt64 → UInt64 → UInt64
  | 0, a, s => let v : UInt64 := (match a with | 1 => a | _ => s); if v < 5 then 7 else v
  | n + 1, a, s => f n a (s + 1)
def g (a : UInt64) (b : UInt64) : UInt64 := f 3 a b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
