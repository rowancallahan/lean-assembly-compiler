-- the first newline in the bytes i .. e - 1, or e
def lineEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && rd x i != 10 then lineEnd n x (i + 1) e else i
-- where the next line starts, if this one ends at j
def nextLine (j e : UInt64) : UInt64 := if j < e then j + 1 else e
-- append the bytes i .. e - 1
def copy : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then copy n x (i + 1) e (put o (rd x i)) else o
