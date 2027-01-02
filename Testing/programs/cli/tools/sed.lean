-- sed [-n] '[N|$|N,M|N,$]COMMAND' < FILE: one command: d (leave the line out), p (print it, once more without -n), s/OLD/NEW/ and s/OLD/NEW/g. OLD and NEW are plain words, not patterns: a script with one of \ . [ * ^ $ & in them is refused.
-- lib: Text Args Opts
-- stdin: yes
-- args: count
-- status: first
def digit (b : UInt64) : UInt64 := if 48 ≤ b && b ≤ 57 then 1 else 0
-- behind the digits at i
def pastNum : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if digit (rd x i) == 1 then pastNum n x (i + 1) else i
-- the number i .. e - 1; from 2^40 on 2^40
def value : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a =>
    if !(i < e) then a else
    let b : UInt64 := a * 10 + (rd x i - 48)
    value n x (i + 1) e (if b < 1099511627776 then b else 1099511627776)
-- the next `/` or the end
def slash : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 || rd x i == 47 then i else slash n x (i + 1)
-- 1 if a byte of i .. e - 1 means something in a pattern
def special : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 0
  | n + 1, x, i, e => if !(i < e) then 0 else if inSet 8 0x5c2e5b2a5e24260a (rd x i) == 1 then 1 else special n x (i + 1) e
-- 1 if the word p .. q - 1 stands at i, before e
def wordAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, q, i, e => if p < q then 0 else 1
  | n + 1, x, p, q, i, e => if p < q then (if i < e && rd x p == rd x i then wordAt n x (p + 1) q (i + 1) e else 0) else 1
-- the line i .. e - 1 with the word p .. q - 1 replaced by r .. s - 1: the first one, or all if g is 1
def replaced : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, r, s, g, i, e, o => o
  | n + 1, x, p, q, r, s, g, i, e, o =>
    if !(i < e) then o else
    if wordAt (len' x) x p q i e == 1 then
      (if g == 1 then replaced n x p q r s g (i + (q - p)) e (copy (len' x) x r s o) else copy (len' x) x (i + (q - p)) e (copy (len' x) x r s o))
    else replaced n x p q r s g (i + 1) e (put o (rd x i))
-- what the script says: the first and the last line it is for (first = 2^41: only the last line), the command (0: wrong), and its words OLD p .. q - 1 and NEW q + 1 .. r - 1; all is 1 for g
structure Script where
  first : UInt64
  last : UInt64
  cmd : UInt64
  word : UInt64
  mid : UInt64
  tail : UInt64
  every : UInt64
def command (x : List UInt8) (a b i : UInt64) : Script :=
  let c : UInt64 := rd x i
  let q : UInt64 := slash (len' x) x (i + 2)
  let r : UInt64 := slash (len' x) x (q + 1)
  let g : UInt64 := if rd x (r + 1) == 103 then 1 else 0
  let ok : UInt64 := if (c == 100 || c == 112) && rd x (i + 1) == 0 then 1 else if c != 115 || rd x (i + 1) != 47 then 0 else if rd x q == 0 || q == i + 2 then 0 else
    if rd x r == 0 || rd x (r + 1 + g) != 0 || special (len' x) x (i + 2) r == 1 then 0 else 1
  { first := a, last := b, cmd := if a == 0 || ok == 0 then 0 else c, word := i + 2, mid := q, tail := r, every := g }
def script (x : List UInt8) (i : UInt64) : Script :=
  if rd x i == 36 then command x 2199023255552 0 (i + 1) else
  if digit (rd x i) == 0 then command x 1 2199023255552 i else
  let j : UInt64 := pastNum (len' x) x i
  let a : UInt64 := value (len' x) x i j 0
  if rd x j != 44 then command x a a j else
  if rd x (j + 1) == 36 then command x a 2199023255552 (j + 2) else
  let k : UInt64 := pastNum (len' x) x (j + 1)
  if k == j + 1 then command x 0 0 k else command x a (value (len' x) x (j + 1) k 0) k
-- 1 if the command is for line k, which ends at j
def chosen (t : Script) (k j e : UInt64) : UInt64 :=
  if t.first == 2199023255552 then (if j == e || j + 1 == e then 1 else 0) else if k == t.first || t.first < k && k ≤ t.last then 1 else 0
-- the end of a line: without a newline if there was none
def close (x : List UInt8) (j e : UInt64) (o : List UInt8) : List UInt8 := if j < e then put o 10 else o
def go : Nat → List UInt8 → Script → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, h, k, i, e, o => o
  | n + 1, x, t, h, k, i, e, o =>
    if !(i < e) then o else
    let j : UInt64 := lineEnd (len' x) x i e
    let c : UInt64 := if chosen t k j e == 1 then t.cmd else 0
    let y : UInt64 := if h == 0 && c != 100 then 1 else 0
    if c == 115 then go n x t h (k + 1) (nextLine j e) e (if h == 0 then close x j e (replaced (len' x) x t.word t.mid (t.mid + 1) t.tail t.every i j o) else o) else
    let o1 := if c == 112 then copy (len' x) x i j o else o
    let o2 := if c == 112 && (h == 0 || j < e) then put o1 10 else o1
    go n x t h (k + 1) (nextLine j e) e (if y == 1 then close x j e (copy (len' x) x i j o2) else o2)
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x6e 0 0).ops
  if p == 0 || p == e then put [] 1 else
  if argEnd (len' x) x p + 1 != e then put [] 2 else
  let t := script x p
  if t.cmd == 0 then put [] 1 else go (len' x) x t (if (optOf x 0x6e 0 110).val == 0 then 0 else 1) 1 e (len x) (put [] 0)
