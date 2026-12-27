def f : Nat → UInt64 → UInt64 → UInt64
  | 0, k, a => a
  | n + 1, k, a => if k == 0 then a else f n (k - 1) (a + k)
def t (a : UInt64) : UInt64 × UInt64 := (a, a + 1)
def m (x : List UInt8) : List UInt8 := let v0 : UInt64 := 1 ; let v1 := f 8 (rd x 0) 2 ; put (put [ ] v0) v1
