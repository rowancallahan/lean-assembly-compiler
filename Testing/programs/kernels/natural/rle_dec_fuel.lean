-- rle_dec_fuel: rle_dec whose inner loop runs on the count itself.
-- of: rle_dec
-- wanted: #14 fuel expression (`c.toNat`)
def rep : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, o => o
  | n + 1, x, b, o => rep n x b (put o b)
def dcd : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i + 1 < len x then dcd n x (i + 2) (rep (rd x i).toNat x (rd x (i + 1)) o) else o
def m (x : List UInt8) : List UInt8 := dcd (len' x) x 0 []
