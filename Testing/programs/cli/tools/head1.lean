-- head1 < FILE: the first line, as `head -n 1`.
-- stdin: yes
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if rd x i == 10 then put o 10 else go n x (i + 1) (put o (rd x i))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
