-- the numbers of awk: whole ones from -2^53 to 2^53, a negative one as 2^64 less. The only place that knows what a number is
-- why: 0 k is the result, 1 the result is no whole number, 2 it is too large, 3 division by zero
structure Calc where
  why : UInt64
  k : UInt64
def isNeg (a : UInt64) : UInt64 := if 9223372036854775808 ≤ a then 1 else 0
def size53 (a : UInt64) : UInt64 := if isNeg a == 1 then 0 - a else a
-- the number of size k; g: 1 for a negative one
def signed (g k : UInt64) : UInt64 := if g == 1 then 0 - k else k
def fit (g k : UInt64) : Calc := if 9007199254740992 < k then { why := 2, k := 0 } else { why := 0, k := signed g k }
def sum53 (a b : UInt64) : Calc := let c : UInt64 := a + b; fit (isNeg c) (size53 c)
def times53 (a b : UInt64) : Calc :=
  let p := size53 a
  let q := size53 b
  if p != 0 && 9007199254740992 / p < q then { why := 2, k := 0 } else fit (if isNeg a == isNeg b then 0 else 1) (p * q)
-- a to the power n, if a is not -1, 0 or 1 and n at most 53
def power : Nat → UInt64 → UInt64 → UInt64 → Calc
  | 0, a, n, r => { why := 0, k := r }
  | f + 1, a, n, r =>
    if n == 0 then { why := 0, k := r } else
    let s := times53 r a
    let k := s.k
    if s.why != 0 then { why := 2, k := 0 } else power f a (n - 1) k
-- o: 0 + 1 - 2 * 3 / 4 % 5 ^
def calc53 (o a b : UInt64) : Calc :=
  if o == 0 then sum53 a b else
  if o == 1 then sum53 a (0 - b) else
  if o == 2 then times53 a b else
  let p := size53 a
  let q := size53 b
  if o == 3 then
    if q == 0 then { why := 3, k := 0 } else
    if p % q == 0 then { why := 0, k := signed (if isNeg a == isNeg b then 0 else 1) (p / q) } else { why := 1, k := 0 }
  else if o == 4 then
    (if q == 0 then { why := 3, k := 0 } else { why := 0, k := signed (isNeg a) (p % q) })
  else if p == 1 then { why := 0, k := if q % 2 == 0 then 1 else a } else
  if isNeg b == 1 then { why := if p == 0 then 3 else 1, k := 0 } else
  if p == 0 then { why := 0, k := if q == 0 then 1 else 0 } else
  if 53 < q then { why := 2, k := 0 } else power 54 a q 1
