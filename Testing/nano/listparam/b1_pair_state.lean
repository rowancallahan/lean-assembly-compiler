def w8 : Nat → UInt64 × List UInt8 → List UInt8
  | 0, s => let (v, o) := s; o
  | n + 1, s => let (v, o) := s; w8 n (v >>> 8, put o v)
def m (x : List UInt8) : List UInt8 := w8 8 (rd x 0, [])
