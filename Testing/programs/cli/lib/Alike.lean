-- 1 for a space or a tab
def blank (c : UInt64) : UInt64 := if c == 32 || c == 9 then 1 else 0
def skip : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blank (rd x i) == 1 then skip n x (i + 1) e else i
-- 1 if the two pieces are equal when a run of blanks is one blank
def alike : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => if i < e || j < d then 0 else 1
  | n + 1, x, i, e, j, d =>
    if i < e && j < d then
      (if blank (rd x i) == 1 && blank (rd x j) == 1 then alike n x (skip 1099511627776 x (i + 1) e) e (skip 1099511627776 x (j + 1) d) d else
      if rd x i == rd x j && blank (rd x i) == 0 then alike n x (i + 1) e (j + 1) d else 0)
    else if i < e || j < d then 0 else 1
