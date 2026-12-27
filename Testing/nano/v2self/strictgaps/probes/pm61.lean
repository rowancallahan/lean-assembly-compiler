def f : Nat → UInt64 → UInt64 → UInt64
  | 0, a, s => s
  | n + 1, a, s => let (p, q) := (a, s); let v := (match p with | 1 => a | _ => q); if v < 5 then f n a 7 else f n a v
def g (a : UInt64) (b : UInt64) : UInt64 := f 3 a b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))
