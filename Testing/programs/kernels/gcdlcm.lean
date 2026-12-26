-- gcdlcm: gcd and lcm of two decimal numbers "a b": ASCII "g l" + newline (lcm = a / g * b, mod 2^64; x / 0 = 0 as in Lean).
-- lib: math
-- wanted: #11 String (split, parse, print by hand)
-- case (hex): 31 32 20 31 38 -> 36 20 33 36 0a
-- case (hex): 30 20 30 -> 30 20 30 0a
-- case (hex): 31 37 20 35 0a -> 31 20 38 35 0a
-- case (hex): 31 30 37 31 20 34 36 32 -> 32 31 20 32 33 35 36 32 0a
-- case (hex): 31 38 34 34 36 37 34 34 30 37 33 37 30 39 35 35 31 36 31 35 20 34 32 39 34 39 36 37 32 39 35 -> 34 32 39 34 39 36 37 32 39 35 20 31 38 34 34 36 37 34 34 30 37 33 37 30 39 35 35 31 36 31 35 0a
-- case (hex): 36 30 30 38 35 31 34 37 35 31 34 33 20 36 38 35 37 -> 36 38 35 37 20 36 30 30 38 35 31 34 37 35 31 34 33 0a
def num : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i < 48 then a else if 57 < rd x i then a else num n x (i + 1) (a * 10 + (rd x i - 48))
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def nend : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i < 48 then i else if 57 < rd x i then i else nend n x (i + 1)
def m (x : List UInt8) : List UInt8 :=
  let a := num (len' x) x 0 0;
  let b := num (len' x) x (nend (len' x) x 0 + 1) 0;
  let g := ugcd a b;
  put (dec 20 x (a / g * b) (put (dec 20 x g []) 32)) 10
