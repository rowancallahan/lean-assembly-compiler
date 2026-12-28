-- headn N < FILE: the first N lines, as `head -n N`.
-- stdin: yes
-- the number in the digits from i up to the 0 byte
def nr : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if rd x i == 0 then a else nr n x (i + 1) (a * 10 + (rd x i - 48))
def wd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i else wd n x (i + 1)
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, o => o
  | n + 1, x, i, a, o =>
    if a == 0 then o else if i < len x then (if rd x i == 10 then go n x (i + 1) (a - 1) (put o 10) else go n x (i + 1) a (put o (rd x i))) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x (wd (len' x) x 0 + 1) (nr (len' x) x 0 0) []
