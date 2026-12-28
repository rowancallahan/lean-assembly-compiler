-- bytesrev < FILE: all bytes, last one first.
-- stdin: yes
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (put o (rd x (len x - i - 1)))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
