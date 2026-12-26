-- sumlines: Sum of the decimal numbers in the input (any non-digit separates), mod 2^64: decimal + newline.
-- wanted: #11 String (`splitOn`, `toNat!`, `toString`)
-- case (hex):  -> 30 0a
-- case (hex): 34 32 -> 34 32 0a
-- case (hex): 31 0a 32 0a 33 0a -> 36 0a
-- case (hex): 31 30 20 32 30 2c 33 30 3b 78 34 30 0a -> 31 30 30 0a
-- case (hex): 31 38 34 34 36 37 34 34 30 37 33 37 30 39 35 35 31 36 31 35 0a 31 0a -> 30 0a
-- case (hex): 30 30 37 20 61 62 63 20 31 30 30 -> 31 30 37 0a
def sl : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, c, t => t + c
  | n + 1, x, i, c, t =>
    if rd x i < 48 then sl n x (i + 1) 0 (t + c)
    else if 57 < rd x i then sl n x (i + 1) 0 (t + c)
    else sl n x (i + 1) (c * 10 + rd x i - 48) t
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def m (x : List UInt8) : List UInt8 := put (dec 20 x (sl (len' x) x 0 0 0) []) 10
