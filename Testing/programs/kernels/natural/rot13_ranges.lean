-- rot13_ranges: rot13 with range tests.
-- of: rot13
-- wanted: #3 `<=`, `&&`, `||`
def r13 (c : UInt64) : UInt64 :=
  if (65 <= c && c <= 77) || (97 <= c && c <= 109) then c + 13
  else if (78 <= c && c <= 90) || (110 <= c && c <= 122) then c - 13 else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (put o (r13 (rd x i)))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
