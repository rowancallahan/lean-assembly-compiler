def tn : Nat → UInt64 → Nat → Nat
  | 0, _, r => r
  | i + 1, a, r => if a < 9223372036854775808 then tn i (a * 2) (r * 2) else tn i (a * 2) (r * 2 + 1)
def toN (a : UInt64) : Nat := tn 64 a 0
def on : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | i + 1, n, w, r => on i (n / 2) (w * 2) (if n % 2 == 1 then r + w else r)
def ofN (n : Nat) : UInt64 := on 64 n 1 0
structure Acc where
  s : Nat
  u : UInt64
def step (c : Acc) : Acc := ⟨c.s + 11837254235068088630, c.u⟩
def loopA : Nat -> Acc -> Acc
  | 0, c => c
  | j + 1, c => loopA j (step c)
def h (cnt : UInt64) : Nat := (loopA (toN cnt) ⟨5557462865584693604, cnt⟩).s

def w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)
def m (x : List UInt8) : List UInt8 := w8 8 x [] (ofN (h (rd x 0)))
