def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def m (x : List UInt8) : List UInt8 := put [] (fact ((rd x 0).toNat % 40) % 251).toUInt64
