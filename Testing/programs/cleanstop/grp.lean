def t (a b : UInt64) : UInt64 × (UInt64 × (UInt64 × UInt64)) :=
  (a, (2, (b, 12345678901234567890)))
def h (a b : UInt64) : UInt64 :=
  let (p, y) := t a b;
  let (q, z) := y;
  let (r, s) := z;
  p + q + r + s
def m (x : List UInt8) : List UInt8 := put [] (h (rd x 0) (rd x 1))
