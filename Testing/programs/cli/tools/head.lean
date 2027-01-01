-- head [-n N | -c N] [FILE ..]: the first N lines (10 if there is no option) or bytes of each file; for more than one
-- operand a heading `==> NAME <==` before each.
-- lib: Text Args Opts Files Num Skip
-- stdin: no
-- args: count
-- files: after = n:c:
-- names: yes
-- status: first
-- the first k lines (c = 0) or bytes of the file in i .. e - 1
def cut (x : List UInt8) (i e c k : UInt64) (o : List UInt8) : List UInt8 :=
  copy (len' x) x i (if c == 0 then skipLines (len' x) x i e k else skipBytes i e k) o
-- `==> NAME <==`, after an empty line if f is 0; the name `-` is written `standard input`
def heading (x : List UInt8) (p f : UInt64) (o : List UInt8) : List UInt8 :=
  let o1 := if f == 1 then o else put o 10
  let o2 := put (put (put (put o1 61) 61) 62) 32
  let o3 := if rd x p == 45 && rd x (p + 1) == 0 then
      put (put (put (put (put (put (put (put (put (put (put (put (put (put o2 115) 116) 97) 110) 100) 97) 114) 100) 32) 105) 110) 112) 117) 116
    else copy (len' x) x p (argEnd (len' x) x p) o2
  put (put (put (put (put o3 32) 60) 61) 61) 10
-- for each name from p up to s its heading and its file from q on; f is 1 before the first. An empty name is a file that
-- could not be read
def each : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, s, f, c, k, o => o
  | n + 1, x, p, q, s, f, c, k, o =>
    if p < s then
      let a : UInt64 := argEnd (len' x) x p
      let e : UInt64 := q + 4 + size x q
      if rd x p == 0 then each n x (a + 1) e s f c k o
      else each n x (a + 1) e s 0 c k (cut x (q + 4) e c k (heading x p f o))
    else o
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let n := optOf x 0 0x6e63 110
  let c := optOf x 0 0x6e63 99
  if n.ops == 0 || n.val != 0 && c.val != 0 then put [] 1 else
  let k : UInt64 := if n.val != 0 then num x n.val else if c.val != 0 then num x c.val else 10
  if 1099511627776 < k then put [] 1 else
  let p : UInt64 := n.ops
  let v : UInt64 := if p < s then (if argEnd (len' x) x p + 1 < s then 1 else 0) else 0
  if v == 0 then cut x (s + 4) (s + 4 + size x s) c.val k (put [] 0)
  else each (len' x) x p s s 1 c.val k (put [] 0)
