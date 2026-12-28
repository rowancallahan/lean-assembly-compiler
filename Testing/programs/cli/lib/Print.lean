-- append a number in decimal
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def digitCount : Nat → UInt64 → UInt64
  | 0, v => 0
  | n + 1, v => if v < 10 then 1 else digitCount n (v / 10) + 1
-- k times the byte b
def fill : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, b, o => o
  | n + 1, x, k, b, o => if k == 0 then o else fill n x (k - 1) b (put o b)
-- append a number in decimal with spaces in front, at least w wide (w up to 4096)
def decPad (x : List UInt8) (v w : UInt64) (o : List UInt8) : List UInt8 :=
  let c := digitCount 20 v
  dec 20 x v (if c < w then fill 4096 x (w - c) 32 o else o)
