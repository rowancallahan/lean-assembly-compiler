-- lines < FILE: how many newlines, as `wc -l`.
-- stdin: yes
def nl : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i == 10 then nl n x (i + 1) (a + 1) else nl n x (i + 1) a
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def m (x : List UInt8) : List UInt8 := put (dec 20 x (nl (len' x) x 0 0) []) 10
