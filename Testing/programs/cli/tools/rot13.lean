-- rot13 < FILE: every letter 13 places on, as `tr A-Za-z N-ZA-Mn-za-m`.
-- stdin: yes
def ro (c : UInt64) : UInt64 :=
  if 65 <= c && c <= 90 then (c - 52) % 26 + 65 else if 97 <= c && c <= 122 then (c - 84) % 26 + 97 else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (put o (ro (rd x i)))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
