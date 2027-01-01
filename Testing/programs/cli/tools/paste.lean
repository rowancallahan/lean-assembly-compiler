-- paste [-s] [-d LIST] FILE ..: line k of all files side by side; with -s the lines of each file in one line.
-- `-` is stdin; without -s each `-` takes the next line of it (the launcher gives all of stdin to the first `-`).
-- lib: Text Args Opts Files
-- stdin: no
-- args: count
-- files: after = sd:
-- names: yes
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
-- is the name at i the one byte `-`
def dash (x : List UInt8) (i : UInt64) : UInt64 := if rd x i == 45 && rd x (i + 1) == 0 then 1 else 0
-- three numbers for each operand from p on: which three it reads from (its own; for `-` those of the first `-`), and the
-- place and the end of its file, which is at q. d is 1 + the place of the first `-` in t, 0 before it
def table : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, p, q, s, d, t => t
  | n + 1, x, p, q, s, d, t =>
    if p < s then
      let w : UInt64 := bsize t
      let e : UInt64 := q + 4 + size x q
      let h : UInt64 := dash x p
      let who : UInt64 := if h == 1 && d != 0 then d - 1 else w
      table n x (argEnd (len' x) x p + 1) e s (if h == 1 && d == 0 then w + 1 else d) (bpush (bpush (bpush t who) (q + 4)) e)
    else t
-- is there a column from k on that has bytes left?
def left : Nat → List UInt8 → UInt64 → Buf → UInt64
  | 0, x, k, t => 0
  | n + 1, x, k, t =>
    if k < bsize t then
      let w : UInt64 := bget t k
      if bget t (w + 1) < bget t (w + 2) then 1 else left n x (k + 3) t
    else 0
-- the lines, side by side: k is the column, q the place in LIST as above
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, c, p, q, k, t, o => o
  | n + 1, x, c, p, q, k, t, o =>
    let w : UInt64 := bget t k
    let i : UInt64 := bget t (w + 1)
    let e : UInt64 := bget t (w + 2)
    let j : UInt64 := lineEnd (len' x) x i e
    let o1 := copy (len' x) x i j o
    let u := bset t (w + 1) (nextLine j e)
    if k + 3 < bsize u then
      (if q == 0 then rows n x c p q (k + 3) u (putSep x c o1)
       else rows n x c p (next x p q) (k + 3) u (putSep x (sep x q) o1))
    else if left (len' x) x 0 u == 1 then rows n x c p p 0 u (put o1 10)
    else put o1 10
-- -s: every file in one line
def each : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, c, p, k, t, o => o
  | n + 1, x, c, p, k, t, o =>
    if k < bsize t then each n x c p (k + 3) t (serial (len' x) x c p p (bget t (k + 1)) (bget t (k + 2)) o)
    else o
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let d := optOf x 0x73 0x64 100
  if d.ops == 0 || !(d.ops < s) then put [] 1 else
  let p : UInt64 := if d.val == 0 || rd x d.val == 0 then 0 else d.val
  if p != 0 && badList (len' x) x p == 1 then put [] 1 else
  let c : UInt64 := if d.val == 0 then 9 else if p == 0 then 256 else sep x p
  let t := table (len' x) x d.ops s s 0 bnew
  if (optOf x 0x73 0x64 115).val == 0 then
    (if left (len' x) x 0 t == 1 then rows 2199023255552 x c p p 0 t (put [] 0) else put [] 0)
  else each (len' x) x c p 0 t (put [] 0)
