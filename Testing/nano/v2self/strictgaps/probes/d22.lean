def f : Nat → UInt64 → UInt64 → UInt64
  | 0, k, a => a
  | n + 1, k, a => if k == 0 then a else f n (k - 1) (a + k)
def m (x : List UInt8) : List UInt8 := let n := 5 ; put [ ] (f 5 (match rd x 0 with | 0 => 3 | _ => 4) 2)
