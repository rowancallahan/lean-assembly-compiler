-- the end of the text i .. e - 1 without the slashes at its end
def noSlash : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => e
  | n + 1, x, i, e => if i < e && rd x (e - 1) == 47 then noSlash n x i (e - 1) else e
-- where the last name in i .. e - 1 starts
def lastName : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => e
  | n + 1, x, i, e => if i < e && rd x (e - 1) != 47 then lastName n x i (e - 1) else e
