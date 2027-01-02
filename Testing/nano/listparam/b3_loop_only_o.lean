def w8 : Nat → UInt64 → List UInt8 → List UInt8
  | 0, v, o => o
  | n + 1, v, o => w8 n (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 (rd x 0) []
