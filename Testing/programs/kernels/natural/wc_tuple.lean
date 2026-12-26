-- wc_tuple: wc in one pass returning (lines, words).
-- of: wc
-- wanted: #1 pair result, `let (l, a) :=`
def sp (c : UInt64) : UInt64 := if c == 32 then 1 else if c == 10 then 1 else if c == 9 then 1 else if c == 13 then 1 else 0
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, x, i, w, l, a => (l, a)
  | n + 1, x, i, w, l, a =>
    let k := if rd x i == 10 then l + 1 else l;
    if sp (rd x i) == 1 then go n x (i + 1) 0 k a else go n x (i + 1) 1 k (a + 1 - w)
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 10 then put o (48 + v) else put (dec n x (v / 10) o) (48 + v % 10)
def m (x : List UInt8) : List UInt8 :=
  let (l, a) := go (len' x) x 0 0 0 0;
  put (dec 20 x (len x) (put (dec 20 x a (put (dec 20 x l []) 32)) 32)) 10
