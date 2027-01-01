def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (((41 : Nat) + (137 : UInt64))) []
