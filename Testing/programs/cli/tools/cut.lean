-- cut -b LIST | -c LIST | -f LIST [-d C] [-s] < FILE: bytes, or fields between the character C (a tab), of each line. LIST: N, N-M, N-, -M with commas between.
-- lib: Text Args Opts Cells
-- stdin: yes
-- args: count
-- status: first
-- where an item of LIST ends: a comma, a space, a tab or e
def itemEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && !(rd x i == 44 || rd x i == 32 || rd x i == 9) then itemEnd n x (i + 1) e else i
-- the item i .. j - 1 with its first `-` at d: from, to
def from1 (x : List UInt8) (i d : UInt64) : UInt64 := if i == d then 1 else numIn x i d
def to1 (x : List UInt8) (i d j : UInt64) : UInt64 := if d == j then from1 x i d else if d + 1 == j then 1099511627776 else numIn x (d + 1) j
def badItem (x : List UInt8) (i d j : UInt64) : UInt64 :=
  if i == j || i == d && d + 1 == j || from1 x i d == 0 || 1099511627776 < to1 x i d j || to1 x i d j < from1 x i d then 1 else 0
def badList : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e =>
    let j : UInt64 := itemEnd (len' x) x i e
    if badItem x i (sepAt (len' x) x 45 i j) j == 1 then 1 else if j < e then badList n x (j + 1) e else 0
-- 1 if k is in the list
def inList : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => 0
  | n + 1, x, i, e, k =>
    let j : UInt64 := itemEnd (len' x) x i e
    let d : UInt64 := sepAt (len' x) x 45 i j
    if from1 x i d ≤ k && k ≤ to1 x i d j then 1 else if j < e then inList n x (j + 1) e k else 0
-- LIST is p .. q - 1; the bytes i .. j - 1, i is number k
def bytes : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, i, j, k, o => o
  | n + 1, x, p, q, i, j, k, o => if i < j then bytes n x p q (i + 1) j (k + 1) (if inList (len' x) x p q k == 1 then put o (rd x i) else o) else o
-- the fields of i .. j - 1; f is 1 if none is printed yet
def fields : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, c, i, j, k, f, o => o
  | n + 1, x, p, q, c, i, j, k, f, o =>
    let h : UInt64 := sepAt (len' x) x c i j
    let g : UInt64 := inList (len' x) x p q k
    let o1 := if g == 1 then copy (len' x) x i h (if f == 1 then o else put o c) else o
    if h < j then fields n x p q c (h + 1) j (k + 1) (if g == 1 then 0 else f) o1 else o1
-- one line; b is 1 for bytes, s is 1 for -s
def line (x : List UInt8) (p q c b s i j : UInt64) (o : List UInt8) : List UInt8 :=
  if b == 1 then put (bytes (len' x) x p q i j 1 o) 10
  else if sepAt (len' x) x c i j == j then (if s == 1 then o else put (copy (len' x) x i j o) 10)
  else put (fields (len' x) x p q c i j 1 1 o) 10
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, c, b, s, i, e, o => o
  | n + 1, x, p, q, c, b, s, i, e, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      go n x p q c b s (nextLine j e) e (line x p q c b s i j o)
    else o
-- the values of the options b, c, f, d, s; 0 for an option that is not there
def run (x : List UInt8) (e b c f d s : UInt64) : List UInt8 :=
  if b != 0 && c != 0 || b + c != 0 && f != 0 || b + c + f == 0 || b + c != 0 && (d != 0 || s != 0) || d != 0 && rd x d != 0 && rd x (d + 1) != 0 then put [] 1 else
  let p : UInt64 := b + c + f
  let q : UInt64 := argEnd (len' x) x p
  if badList (len' x) x p q == 1 then put [] 1 else
  go (len' x) x p q (if d == 0 then 9 else rd x d) (if b + c == 0 then 0 else 1) (if s == 0 then 0 else 1) e (len x) (put [] 0)
def value (x : List UInt8) (q : UInt64) : UInt64 := (optOf x 0x736e 0x64666362 q).val
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  if (optOf x 0x736e 0x64666362 0).ops != e then put [] 1 else run x e (value x 98) (value x 99) (value x 102) (value x 100) (value x 115)
