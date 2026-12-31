def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))
def l (x : List UInt8) (o : Bytes) : UInt64 := len o
def m (x : List UInt8) : List UInt8 := put [] (l x (f (len' x) x 0 []))
