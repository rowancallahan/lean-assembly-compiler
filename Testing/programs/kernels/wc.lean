-- wc: wc: lines, words, bytes as "L W B" + newline (decimal).
-- wanted: #3 `||`; #2 Bool flag as 0/1 (one pass with a pair result compiles: natural/wc_tuple)
-- case (hex):  -> 30 20 30 20 30 0a
-- case (hex): 68 65 6c 6c 6f -> 30 20 31 20 35 0a
-- case (hex): 68 65 6c 6c 6f 20 77 6f 72 6c 64 0a -> 31 20 32 20 31 32 0a
-- case (hex): 20 20 61 09 62 0d 0a 63 20 64 20 65 0a 0a -> 33 20 35 20 31 34 0a
-- case (hex): 6f 6e 65 0a 74 77 6f 0a 74 68 72 65 65 -> 32 20 33 20 31 33 0a
-- case (hex): 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 78 20 -> 30 20 36 30 20 31 32 30 0a
def sp (c : UInt64) : UInt64 := if c == 32 then 1 else if c == 10 then 1 else if c == 9 then 1 else if c == 13 then 1 else 0
def nl : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i == 10 then nl n x (i + 1) (a + 1) else nl n x (i + 1) a
def wd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, w, a => a
  | n + 1, x, i, w, a => if sp (rd x i) == 1 then wd n x (i + 1) 0 a else wd n x (i + 1) 1 (a + 1 - w)
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def m (x : List UInt8) : List UInt8 :=
  put (dec 20 x (len x) (put (dec 20 x (wd (len' x) x 0 0 0) (put (dec 20 x (nl (len' x) x 0 0) []) 32)) 32)) 10
