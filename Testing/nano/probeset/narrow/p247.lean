def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if rd x i == 0 then f n x (i + 1) o else f n x (i + 1) (put o (rd x i))
def m (x : List UInt8) : List UInt8 := f (len' x) x 0 []
