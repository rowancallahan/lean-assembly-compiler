-- Lean takes `UInt64 % Nat` here: the shift of two plain numbers is a `Nat`
def g (p : UInt32) (q : UInt64) : UInt64 := (q <<< 3) % (if p ≤ p then 9223372036854775807 else (100 >>> 9181111161096457210))
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0).toUInt32 (rd x 1))
