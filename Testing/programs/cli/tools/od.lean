-- od [-A d|o|x|n] [-t o1|o2|x1|x2|u1|u2|c] [-bcv] < FILE: 16 bytes to a line as numbers, the place in front. One format only; `*` for more lines like the one before.
-- lib: Text Args Opts Print Same
-- stdin: yes
-- args: count
-- status: first
-- k in base b, with zeros in front until it is w wide
def based : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, w, k, o => o
  | n + 1, x, b, w, k, o =>
    if w == 0 && k == 0 then o else put (based n x b (if w == 0 then 0 else w - 1) (k / b) o) (if k % b < 10 then 48 + k % b else 87 + k % b)
-- the letter of a byte after a backslash, or 0
def letter (b : UInt64) : UInt64 :=
  if b == 0 then 48 else if b == 7 then 97 else if b == 8 then 98 else if b == 9 then 116 else if b == 10 then 110 else if b == 11 then 118 else if b == 12 then 102 else if b == 13 then 114 else 0
def char (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 :=
  if letter b != 0 then put (put (put o 32) 92) (letter b) else if 32 ≤ b && b < 127 then put (put (put o 32) 32) b else based 32 x 8 3 b o
-- formats: 1 o1, 2 o2, 3 x1, 4 x2, 5 u1, 6 u2, 7 c
def cell (x : List UInt8) (k b : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 1 then based 32 x 8 3 b o else if k == 2 then based 32 x 8 6 b o else if k == 3 then based 32 x 16 2 b o else if k == 4 then based 32 x 16 4 b o else
  if k == 5 then decPad x b 3 o else if k == 6 then decPad x b 5 o else char x b o
def cells : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, i, j, o => o
  | n + 1, x, k, i, j, o =>
    if !(i < j) then o else
    if k == 2 || k == 4 || k == 6 then cells n x k (i + 2) j (cell x k (rd x i + (if i + 1 < j then rd x (i + 1) * 256 else 0)) (put o 32)) else cells n x k (i + 1) j (cell x k (rd x i) (put o 32))
-- the place p; a is the letter of the base, d o x n
def place (x : List UInt8) (a p : UInt64) (o : List UInt8) : List UInt8 :=
  if a == 110 then o else if a == 100 then based 32 x 10 7 p o else if a == 120 then based 32 x 16 6 p o else based 32 x 8 7 p o
-- s is 1 after a `*`; all is 1 for -v; the input starts at b
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, a, all, b, i, e, s, o => o
  | n + 1, x, k, a, all, b, i, e, s, o =>
    if !(i < e) then (if a == 110 then o else put (place x a (i - b) o) 10) else
    let j : UInt64 := if e - i < 16 then e else i + 16
    let q : UInt64 := if all == 1 || i == b || e - i < 16 then 0 else same 16 x (i - 16) i i j
    if q == 0 then go n x k a all b j e 0 (put (cells 16 x k i j (place x a (i - b) o)) 10) else
    go n x k a all b j e 1 (if s == 1 then o else put (put o 42) 10)
-- the format at p: a letter and maybe 1 or 2; 0: wrong
def format (x : List UInt8) (p : UInt64) : UInt64 :=
  let c : UInt64 := rd x p
  let d : UInt64 := rd x (p + 1)
  if c == 99 && d == 0 then 7 else if d != 49 && d != 50 then 0 else if rd x (p + 2) != 0 then 0 else
  if c == 111 then d - 48 else if c == 120 then d - 46 else if c == 117 then d - 44 else 0
def optVal (x : List UInt8) (q : UInt64) : UInt64 := (optOf x 0x766362 0x7441 q).val
def m (x : List UInt8) : List UInt8 :=
  let b : UInt64 := argsEnd x
  if (optOf x 0x766362 0x7441 0).ops != b then put [] 1 else
  let t : UInt64 := optVal x 116
  let c : UInt64 := optVal x 99
  let d : UInt64 := optVal x 98
  if t != 0 && c != 0 || t != 0 && d != 0 || c != 0 && d != 0 then put [] 1 else
  let k : UInt64 := if t != 0 then format x t else if c != 0 then 7 else if d != 0 then 1 else 2
  let p : UInt64 := optVal x 65
  let a : UInt64 := if p == 0 then 111 else if rd x (p + 1) != 0 then 0 else rd x p
  if k == 0 || a != 100 && a != 111 && a != 120 && a != 110 then put [] 1 else
  go (len' x) x k a (if optVal x 118 == 0 then 0 else 1) b b (len x) 0 (put [] 0)
