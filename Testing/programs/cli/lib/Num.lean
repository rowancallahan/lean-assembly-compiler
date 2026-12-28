-- the number at i, digits up to a 0 byte. Everything from 2^40 on counts as 2^40; 2^41 if it is not a number
def numGo : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a =>
    if rd x i == 0 then a else if rd x i < 48 || 57 < rd x i then 2199023255552 else
    let b : UInt64 := a * 10 + (rd x i - 48)
    numGo n x (i + 1) (if b < 1099511627776 then b else 1099511627776)
def num (x : List UInt8) (i : UInt64) : UInt64 := if rd x i == 0 then 2199023255552 else numGo (len' x) x i 0
