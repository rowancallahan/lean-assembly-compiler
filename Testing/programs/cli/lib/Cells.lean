-- the first byte c in i .. e - 1, or e
def sepAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e => i
  | n + 1, x, c, i, e => if i < e && rd x i != c then sepAt n x c (i + 1) e else i
-- the number in the digits i .. e - 1; at most 2^40; 2^41 if it is not a number
def numGo2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a =>
    if i < e then
      (if rd x i < 48 || 57 < rd x i then 2199023255552 else
        let b : UInt64 := a * 10 + (rd x i - 48)
        numGo2 n x (i + 1) e (if b < 1099511627776 then b else 1099511627776))
    else a
def numIn (x : List UInt8) (i e : UInt64) : UInt64 := if i < e then numGo2 (len' x) x i e 0 else 2199023255552
