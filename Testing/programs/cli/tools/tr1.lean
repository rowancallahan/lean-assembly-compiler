-- tr1 A B < FILE: every byte A becomes B, as `tr A B` with one character each.
-- stdin: yes
def sw (a b c : UInt64) : UInt64 := if c == a then b else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i < len x then go n x (i + 1) (put o (sw (rd x 0) (rd x 2) (rd x i))) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x 4 []
