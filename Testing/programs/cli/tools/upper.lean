-- upper < FILE: small letters to capitals, as `tr a-z A-Z`.
-- stdin: yes
def up (c : UInt64) : UInt64 := if 97 <= c && c <= 122 then c - 32 else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (put o (up (rd x i)))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
