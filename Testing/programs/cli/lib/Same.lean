-- 1 if the text i .. e - 1 is the text j .. d - 1
def same : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => if i < e || j < d then 0 else 1
  | n + 1, x, i, e, j, d =>
    if i < e && j < d then (if rd x i == rd x j then same n x (i + 1) e (j + 1) d else 0) else if i < e || j < d then 0 else 1
