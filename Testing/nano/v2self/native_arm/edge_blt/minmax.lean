-- minmax: signed min and max (the idiom `a + 2^63 < b + 2^63`, Gen's `blt`, both operand orders, in a loop and nested).
-- The input is read as 8-byte big-endian words (a short tail is dropped). Output: signed min, signed max (8 bytes each,
-- little-endian), then one byte per word: its offset in the input plus 0 if negative, 1 if zero, 2 if positive.
-- Empty input: min = 2^63 - 1, max = 2^63.
def n2 (a b : UInt64) : UInt64 := if a + 9223372036854775808 < b + 9223372036854775808 then a else b
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def s2 (a z : UInt64) : UInt64 :=
  if a + 9223372036854775808 < z + 9223372036854775808 then 0 else if z + 9223372036854775808 < a + 9223372036854775808 then 2 else 1
def w : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => w n x (i + 1) (a * 256 + rd x i)
def p : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => p n x (v >>> 8) (put o v)
def g : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, b, o => p 8 x b (p 8 x a o)
  | n + 1, x, i, a, b, o =>
    if len x < i + 8 then p 8 x b (p 8 x a o) else g n x (i + 8) (n2 a (w 8 x i 0)) (x2 b (w 8 x i 0)) o
def h : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if len x < i + 8 then o else h n x (i + 8) (put o (s2 (w 8 x i 0) 0 + i))
def m (x : List UInt8) : List UInt8 := h (len' x) x 0 (g (len' x) x 0 9223372036854775807 9223372036854775808 [])
