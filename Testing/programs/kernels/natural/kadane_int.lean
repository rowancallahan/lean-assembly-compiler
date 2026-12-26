-- kadane_int: kadane on `Int`.
-- of: kadane
-- wanted: #8 `Int` (and `max`)
def sx (b : UInt64) : Int := if b < 128 then b.toNat else (b.toNat : Int) - 256
def kd : Nat → List UInt8 → UInt64 → Int → Int → Int
  | 0, x, i, c, b => b
  | n + 1, x, i, c, b =>
    if i < len x then
      let t := max (sx (rd x i)) (c + sx (rd x i));
      kd n x (i + 1) t (max b t)
    else b
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  if len x == 0 then [] else w8 8 x (UInt64.ofInt (kd (len' x) x 1 (sx (rd x 0)) (sx (rd x 0)))) []
