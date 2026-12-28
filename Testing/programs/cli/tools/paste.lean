-- paste [-s] [-d LIST] FILE1 FILE2: line k of both files side by side; with -s the lines of each file in one line.
-- lib: Text Args Opts Files
-- stdin: no
-- args: count
-- files: 2
-- status: first
-- the character at i in LIST: 256 for "\0", which is no character at all
def sep (x : List UInt8) (i : UInt64) : UInt64 :=
  if rd x i != 92 then rd x i else
  let c : UInt64 := rd x (i + 1)
  if c == 110 then 10 else if c == 116 then 9 else if c == 48 then 256 else if c == 92 then 92 else if c == 98 then 8 else if c == 102 then 12 else if c == 114 then 13 else if c == 118 then 11 else c
-- the next place in LIST, which starts at p
def next (x : List UInt8) (p i : UInt64) : UInt64 :=
  let j : UInt64 := if rd x i == 92 then i + 2 else i + 1
  if rd x j == 0 then p else j
-- 1 if a backslash is the last character
def badList : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i => if rd x i == 0 then 0 else if rd x i != 92 then badList n x (i + 1) else if rd x (i + 1) == 0 then 1 else badList n x (i + 2)
def putSep (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 := if c < 256 then put o c else o
def side0 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, i, e, j, d, o => o
  | n + 1, x, c, i, e, j, d, o =>
    if i < e || j < d then
      let k : UInt64 := lineEnd (len' x) x i e
      let l : UInt64 := lineEnd (len' x) x j d
      let o1 := putSep x c (copy (len' x) x i k o)
      side0 n x c (nextLine k e) e (nextLine l d) d (put (copy (len' x) x j l o1) 10)
    else o
-- q is the place in LIST, p its start; if q is 0, c is the character
def serial : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, p, q, i, e, o => put o 10
  | n + 1, x, c, p, q, i, e, o =>
    let k : UInt64 := lineEnd (len' x) x i e
    let j : UInt64 := nextLine k e
    if j < e then
      (if q == 0 then serial n x c p q j e (putSep x c (copy (len' x) x i k o))
       else serial n x c p (next x p q) j e (putSep x (sep x q) (copy (len' x) x i k o)))
    else put (copy (len' x) x i k o) 10
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let d := optOf x 0x73 0x64 100
  if d.ops != s then put [] 1 else
  let p : UInt64 := if d.val == 0 || rd x d.val == 0 then 0 else d.val
  if p != 0 && badList (len' x) x p == 1 then put [] 1 else
  let c : UInt64 := if d.val == 0 then 9 else if p == 0 then 256 else sep x p
  let e : UInt64 := s + 4 + size x s
  if (optOf x 0x73 0x64 115).val == 0 then side0 (len' x) x c (s + 4) e (e + 4) (e + 4 + size x e) (put [] 0) else
  serial (len' x) x c p p (e + 4) (e + 4 + size x e) (serial (len' x) x c p p (s + 4) e (put [] 0))
