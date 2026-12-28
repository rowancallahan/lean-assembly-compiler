-- glob PATTERN < FILE: the lines with a piece that fits PATTERN: `*` is any number of characters, `?` is one, everything else is itself. As grep with `.*` and `.`.
-- stdin: yes
-- empty: 1
def wd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i else wd n x (i + 1)
def cp : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cp n x (i + 1) e (put o (rd x i)) else o
-- the pattern from k up to its next star or its end, against the text at i: 0 if it does not fit before e, or 1 + the place after it
def sg : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, k, i, e => 0
  | n + 1, x, k, i, e =>
    let c := rd x k;
    if c == 0 then i + 1 else if c == 42 then i + 1 else
    if i < e then (if c == 63 then sg n x (k + 1) (i + 1) e else if c == rd x i then sg n x (k + 1) (i + 1) e else 0) else 0
-- 1 if the pattern from k fits somewhere in the text from i to e: the first place for each piece between two stars
def fd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, k, i, e => 0
  | n + 1, x, k, i, e =>
    let c := rd x k;
    if c == 0 then 1 else if c == 42 then fd n x (k + 1) i e else
    let q := sg (len' x) x k i e;
    if q == 0 then (if i < e then fd n x k (i + 1) e else 0) else fd n x (k + (q - 1 - i)) (q - 1) e
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, i, o => o
  | n + 1, x, s, i, o =>
    if i < len x then
      if rd x i == 10 then
        (if fd (len' x) x 0 s i == 1 then go n x (i + 1) (i + 1) (put (cp (len' x) x s i o) 10) else go n x (i + 1) (i + 1) o)
      else go n x s (i + 1) o
    else if s < i then (if fd (len' x) x 0 s i == 1 then put (cp (len' x) x s i o) 10 else o) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x (wd (len' x) x 0 + 1) (wd (len' x) x 0 + 1) []
