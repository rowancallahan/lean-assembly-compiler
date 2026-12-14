def r : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => if a == 0 then 7 else r n (a - 1) + 1

def m (x : List UInt8) : List UInt8 := put [] (r 100000000 (rd x 0 * 1000000))
