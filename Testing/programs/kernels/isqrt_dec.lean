-- isqrt_dec: Integer square root of a decimal number: ASCII in, ASCII out + newline.
-- lib: math
-- wanted: #11 String (`String.toNat!`, `toString`: decimal parse and print by hand)
-- case (hex): 30 -> 30 0a
-- case (hex): 31 0a -> 31 0a
-- case (hex): 39 39 -> 39 0a
-- case (hex): 31 30 30 30 30 30 30 -> 31 30 30 30 0a
-- case (hex): 31 38 34 34 36 37 34 34 30 37 33 37 30 39 35 35 31 36 31 35 -> 34 32 39 34 39 36 37 32 39 35 0a
-- case (hex): 31 35 32 34 31 35 37 38 37 35 30 31 39 30 35 32 31 30 -> 33 39 30 34 30 34 36 34 35 0a
def num : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i < 48 then a else if 57 < rd x i then a else num n x (i + 1) (a * 10 + (rd x i - 48))
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def m (x : List UInt8) : List UInt8 := put (dec 20 x (usqrt (num (len' x) x 0 0)) []) 10
