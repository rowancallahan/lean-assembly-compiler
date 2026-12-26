def z : Nat → UInt64
  | 0 => 1
  | n + 1 => 2
def m (x : List UInt8) : List UInt8 := put [] (z 3)
