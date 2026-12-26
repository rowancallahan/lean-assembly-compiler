def z (n : Nat) : Nat := n + 1
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
