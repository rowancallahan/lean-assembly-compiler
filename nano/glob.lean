-- SPDX-License-Identifier: GPL-2.0-only
-- glob: which names in a directory fit a pattern. The input: the directory as it is typed, 0, the pattern, 0, the directory as text, as `ls` has it. In the pattern 1 is a `*` and 2 a `?`; small letters and capitals are the same
-- The answer: 0 and the names, the directory in front of each, a newline behind it, in the order of the directory; 1: there is none; 2: one would begin with `-`
-- lib: Text
def up (b : UInt64) : UInt64 := if 97 ≤ b && b ≤ 122 then b - 32 else b
-- the pattern from p on against the name from i to e: the place in the pattern where they part, or where a `*` or the end is
def seg : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, i, e => p
  | n + 1, x, p, i, e =>
    if rd x p < 2 then p else if i < e && (rd x p == 2 || up (rd x p) == up (rd x i)) then seg n x (p + 1) (i + 1) e else p
-- 1 if they fit; f is 1 if a `*` stands before p. Only the last `*` tries again
def fit : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, i, e, f => 0
  | n + 1, x, p, i, e, f =>
    let q : UInt64 := seg (len' x) x p i e
    if rd x q == 1 then fit n x (q + 1) (i + (q - p)) e 1 else
    if rd x q == 0 && i + (q - p) == e then 1 else
    if f == 1 && i < e then fit n x p (i + 1) e 1 else 0
-- the first byte b from i on, or e
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, b => i
  | n + 1, x, i, e, b => if i < e then (if rd x i == b then i else upto n x (i + 1) e b) else i
-- 1 if the letters s, up to 8 in a number, stand at i, before e
def says : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, s => 1
  | n + 1, x, i, e, s => if s == 0 then 1 else if i < e && rd x i == s &&& 255 then says n x (i + 1) e (s >>> 8) else 0
def digits1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e => if i < e then (if 48 ≤ rd x i && rd x i ≤ 57 then digits1 n x (i + 1) e else 0) else 1
def isDir (x : List UInt8) (s a : UInt64) : UInt64 := if a - s == 3 then says 8 x s a 0x726964 else 0
-- in the line from s to j, whose first word ends at a, the end of the name, which begins at a + 1; 0 if there is none
def nameEnd (x : List UInt8) (s j a : UInt64) : UInt64 :=
  if a == s || !(a < j) then 0 else
  let z : UInt64 := upto (len' x) x (a + 1) j 32
  let d : UInt64 := isDir x s a
  if d == 0 && digits1 (len' x) x s a == 0 then 0 else
  if z < j && says 8 x z j 0x20676e6f6c20 == 0 then 0 else
  if z == a + 1 then 0 else
  let e : UInt64 := if d == 1 then z - 1 else z
  if e == a + 1 then 0 else
  if e - (a + 1) == 4 && says 8 x (a + 1) e 0x6532785c == 1 then 0 else
  if e - (a + 1) == 8 && says 8 x (a + 1) e 0x6532785c6532785c == 1 then 0 else e
-- the same, and 0 if it does not fit the pattern at p
def hit (x : List UInt8) (p s j a : UInt64) : UInt64 :=
  let e : UInt64 := nameEnd x s j a
  if e == 0 then 0 else if rd x (a + 1) == 46 && rd x p != 46 then 0 else if fit (len' x) x p (a + 1) e 0 == 1 then e else 0
-- 1: none, 0: some, 2: one begins with `-`; d is the length of the directory's name
def scan : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, d, p, s, r => r
  | n + 1, x, d, p, s, r =>
    if s < len x then
      let j : UInt64 := upto (len' x) x s (len x) 10
      let a : UInt64 := upto (len' x) x s j 32
      if hit x p s j a == 0 then scan n x d p (j + 1) r else
      if rd x (if d == 0 then a + 1 else 0) == 45 then 2 else scan n x d p (j + 1) 0
    else r
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, d, p, s, o => o
  | n + 1, x, d, p, s, o =>
    if s < len x then
      let j : UInt64 := upto (len' x) x s (len x) 10
      let a : UInt64 := upto (len' x) x s j 32
      let e : UInt64 := hit x p s j a
      go n x d p (j + 1) (if e == 0 then o else put (copy (len' x) x (a + 1) e (copy (len' x) x 0 d o)) 10)
    else o
def m (x : List UInt8) : List UInt8 :=
  let d : UInt64 := upto (len' x) x 0 (len x) 0
  let b : UInt64 := upto (len' x) x (d + 1) (len x) 0
  let r : UInt64 := scan (len' x) x d (d + 1) (b + 1) 1
  if r == 0 then go (len' x) x d (d + 1) (b + 1) (put [] 0) else put [] r
