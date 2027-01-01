def tn : Nat → UInt64 → Nat → Nat
  | 0, _, r => r
  | i + 1, a, r => if a < 9223372036854775808 then tn i (a * 2) (r * 2) else tn i (a * 2) (r * 2 + 1)
def toN (a : UInt64) : Nat := tn 64 a 0
def on : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | i + 1, n, w, r => on i (n / 2) (w * 2) (if n % 2 == 1 then r + w else r)
def ofN (n : Nat) : UInt64 := on 64 n 1 0
def buildList : Nat → List UInt8 → List UInt8
  | 0, o => o
  | n + 1, o => buildList n (put o 7)
def g (u : UInt64) : UInt64 :=
  let lst : List UInt8 := buildList 50 [];
  let ln : Nat := len' lst;
  ofN ln
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))
