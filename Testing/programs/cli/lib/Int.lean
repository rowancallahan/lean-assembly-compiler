-- the number at i, which may have a sign, as 2^41 + the number; 0 if it is none, or 2^40 or more away from 0
def int (x : List UInt8) (i : UInt64) : UInt64 :=
  let a : UInt64 := num x (if rd x i == 45 || rd x i == 43 then i + 1 else i)
  if 1099511627776 ≤ a then 0 else if rd x i == 45 then 2199023255552 - a else 2199023255552 + a
