-- collatz: Collatz: number of steps for n (8 bytes LE) to reach 1, at most 1000; 8 bytes LE.
-- wanted: #2 Nat (`n % 2`, unbounded `3 * n + 1`: here wrapping UInt64)
-- case (hex): 00 00 00 00 00 00 00 00 -> 00 00 00 00 00 00 00 00
-- case (hex): 01 00 00 00 00 00 00 00 -> 00 00 00 00 00 00 00 00
-- case (hex): 06 00 00 00 00 00 00 00 -> 08 00 00 00 00 00 00 00
-- case (hex): 1b 00 00 00 00 00 00 00 -> 6f 00 00 00 00 00 00 00
-- case (hex): a7 c8 0c 00 00 00 00 00 -> 0c 02 00 00 00 00 00 00
-- case (hex): ff ff ff ff ff ff ff ff -> 6b 02 00 00 00 00 00 00
-- case (hex): bf ce f8 27 00 00 00 00 -> da 03 00 00 00 00 00 00
def cz : Nat → UInt64 → UInt64 → UInt64
  | 0, v, s => s
  | n + 1, v, s => if v < 2 then s else if (v &&& 1) == 0 then cz n (v >>> 1) (s + 1) else cz n (3 * v + 1) (s + 1)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (cz 1000 (r8 8 x 7 0) 0) []
