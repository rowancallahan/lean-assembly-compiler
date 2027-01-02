-- varint_dec_shift: varint_dec with the shift count as loop state.
-- of: varint_dec
-- wanted: #20 variable shift amount
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def vd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, s, o => o
  | n + 1, x, i, a, s, o =>
    if rd x i < 128 then vd n x (i + 1) 0 0 (w8 8 x (a ||| (rd x i <<< s)) o)
    else vd n x (i + 1) (a ||| ((rd x i &&& 127) <<< s)) (s + 7) o
def m (x : List UInt8) : List UInt8 := vd (len' x) x 0 0 0 []
