-- slt: the signed compare idiom `a + 2^63 < b + 2^63` (Gen's `blt`; J -> ARM translator: `subs; b.lt`).
-- Each input byte v becomes the word w = v << 56 (negative iff v >= 128). Output: per byte '1' if w < 0 (signed) else '0',
-- then the top byte of the signed maximum of all w (start: the most negative word).
-- example input (hex): 61 ff 62 80 01   expect (hex): 30 31 30 31 30 62
def n2 (a b : UInt64) : UInt64 := if a + 9223372036854775808 < b + 9223372036854775808 then 49 else 48
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def g : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, o => put o (a >>> 56)
  | n + 1, x, i, a, o => g n x (i + 1) (x2 a ((rd x i) <<< 56)) (put o (n2 ((rd x i) <<< 56) 0))
def m (x : List UInt8) : List UInt8 := g (len' x) x 0 9223372036854775808 []
