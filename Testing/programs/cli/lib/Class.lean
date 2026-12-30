-- which class `[:name:]` stands at i; 0: none
def classAt (x : List UInt8) (i : UInt64) : UInt64 :=
  if lit 8 x i 0x3a5b == 0 then 0 else
  if lit 8 x (i + 2) 0x5d3a6168706c61 == 1 then 1 else if lit 8 x (i + 2) 0x5d3a7469676964 == 1 then 2 else if lit 8 x (i + 2) 0x5d3a6d756e6c61 == 1 then 3 else
  if lit 8 x (i + 2) 0x5d3a7265707075 == 1 then 4 else if lit 8 x (i + 2) 0x5d3a7265776f6c == 1 then 5 else if lit 8 x (i + 2) 0x5d3a6563617073 == 1 then 6 else
  if lit 8 x (i + 2) 0x5d3a6b6e616c62 == 1 then 7 else if lit 8 x (i + 2) 0x5d3a74636e7570 == 1 then 8 else if lit 8 x (i + 2) 0x5d3a746e697270 == 1 then 9 else
  if lit 8 x (i + 2) 0x5d3a6870617267 == 1 then 10 else if lit 8 x (i + 2) 0x5d3a6c72746e63 == 1 then 11 else if lit 8 x (i + 2) 0x5d3a746967696478 == 1 then 12 else 0
-- 1 if c is in the class k
def inClass (k c : UInt64) : UInt64 :=
  let d : UInt64 := if 48 ≤ c && c ≤ 57 then 1 else 0
  let u : UInt64 := if 65 ≤ c && c ≤ 90 then 1 else 0
  let l : UInt64 := if 97 ≤ c && c ≤ 122 then 1 else 0
  let g : UInt64 := if 33 ≤ c && c ≤ 126 then 1 else 0
  if k == 1 then u + l else if k == 2 then d else if k == 3 then u + l + d else if k == 4 then u else if k == 5 then l else
  if k == 6 then (if c == 32 || 9 ≤ c && c ≤ 13 then 1 else 0) else if k == 7 then (if c == 32 || c == 9 then 1 else 0) else
  if k == 8 then g - (u + l + d) else if k == 9 then (if c == 32 then 1 else g) else if k == 10 then g else if k == 11 then (if c < 32 || c == 127 then 1 else 0) else
  if d == 1 || 65 ≤ c && c ≤ 70 || 97 ≤ c && c ≤ 102 then 1 else 0
