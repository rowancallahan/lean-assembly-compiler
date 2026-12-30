-- awk: what a backslash stands for
def isOct (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 55 then 1 else 0
-- the number in up to three digits 0 .. 7
structure Oct where
  k : UInt64
  to : UInt64
def octAt (h : Buf) (i e : UInt64) : Oct :=
  if !(i < e && isOct (bget h i) == 1) then { k := 0, to := i } else
  let a : UInt64 := bget h i - 48
  if !(i + 1 < e && isOct (bget h (i + 1)) == 1) then { k := a, to := i + 1 } else
  let b : UInt64 := a * 8 + (bget h (i + 1) - 48)
  if !(i + 2 < e && isOct (bget h (i + 2)) == 1) then { k := b, to := i + 2 } else { k := b * 8 + (bget h (i + 2) - 48), to := i + 3 }
-- the byte that \c stands for, 0 if none
def slashByte (c : UInt64) : UInt64 :=
  if c == 110 then 10 else if c == 116 then 9 else if c == 114 then 13 else if c == 97 then 7 else if c == 98 then 8 else if c == 102 then 12 else if c == 118 then 11 else if c == 92 || c == 34 || c == 47 then c else 0
