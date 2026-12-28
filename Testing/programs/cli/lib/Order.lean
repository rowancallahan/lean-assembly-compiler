-- the texts i .. e - 1 and j .. d - 1 in the order of their bytes: 0 before, 1 equal, 2 after
def order : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => if i < e then 2 else if j < d then 0 else 1
  | n + 1, x, i, e, j, d =>
    if i < e && j < d then (if rd x i < rd x j then 0 else if rd x j < rd x i then 2 else order n x (i + 1) e (j + 1) d) else if i < e then 2 else if j < d then 0 else 1
