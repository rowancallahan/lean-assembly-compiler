def gcd (a b : Nat) : Nat := if h : b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
def m (x : List UInt8) : List UInt8 := put [] (gcd (rd x 0).toNat (rd x 1).toNat).toUInt64
