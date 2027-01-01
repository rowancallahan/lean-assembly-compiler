-- join [-t C] [-a 1 | -v 1 | -v 2] FILE1 FILE2: each line of FILE1 with each line of FILE2 that has the same first field. -a 1: also the lines of FILE1 without a partner; -v 1, -v 2: only those of one file; both: those of both files, in the order of their keys (right if each file is sorted).
-- lib: Text Args Opts AllOpts Files Same Order
-- stdin: no
-- args: count
-- files: 2
-- status: first
-- 1 if the byte b ends a field; c is the separator, 256: blanks
def isSep (c b : UInt64) : UInt64 := if b == c || c == 256 && (b == 32 || b == 9) then 1 else 0
-- where the first field starts and ends, in the line i .. j - 1
def fieldStart : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, j => i
  | n + 1, x, c, i, j => if c == 256 && i < j && isSep c (rd x i) == 1 then fieldStart n x c (i + 1) j else i
def fieldEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, j => i
  | n + 1, x, c, i, j => if i < j && isSep c (rd x i) == 0 then fieldEnd n x c (i + 1) j else i
-- the bytes i .. j - 1, but one space for blanks one after the other if c is 256; s is 1 after a blank
def rest : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, s, i, j, o => o
  | n + 1, x, c, s, i, j, o =>
    if !(i < j) then o else
    if c == 256 && isSep c (rd x i) == 1 then rest n x c 1 (i + 1) j (if s == 1 then o else put o 32) else rest n x c 0 (i + 1) j (put o (rd x i))
-- the lines k .. f - 1 with the first field p .. q - 1; the line of that field ends at j
def pairs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, p, q, j, k, f, o => o
  | n + 1, x, c, p, q, j, k, f, o =>
    if !(k < f) then o else
    let l : UInt64 := lineEnd (len' x) x k f
    let r : UInt64 := fieldStart (len' x) x c k l
    let s : UInt64 := fieldEnd (len' x) x c r l
    pairs n x c p q j (nextLine l f) f (if same (len' x) x p q r s == 1 then put (rest (len' x) x c 0 s l (rest (len' x) x c 0 q j (copy (len' x) x p q o))) 10 else o)
def found : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, p, q, k, f => 0
  | n + 1, x, c, p, q, k, f =>
    if !(k < f) then 0 else
    let l : UInt64 := lineEnd (len' x) x k f
    let r : UInt64 := fieldStart (len' x) x c k l
    if same (len' x) x p q r (fieldEnd (len' x) x c r l) == 1 then 1 else found n x c p q (nextLine l f) f
-- a, u: 1 to write the pairs, and the lines without a partner
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, a, u, i, e, k, f, o => o
  | n + 1, x, c, a, u, i, e, k, f, o =>
    if !(i < e) then o else
    let j : UInt64 := lineEnd (len' x) x i e
    let p : UInt64 := fieldStart (len' x) x c i j
    let q : UInt64 := fieldEnd (len' x) x c p j
    let o1 := if a == 1 then pairs (len' x) x c p q j k f o else o
    go n x c a u (nextLine j e) e k f (if u == 1 && found (len' x) x c p q k f == 0 then put (rest (len' x) x c 0 q j (copy (len' x) x p q o1)) 10 else o1)
-- 1 if among the options from k on there is a -v whose value is the one byte d
def asked : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, d, b => 0
  | n + 1, x, k, d, b =>
    if k < bsize b then
      (if bget b k == 118 && rd x (bget b (k + 1)) == d && rd x (bget b (k + 1) + 1) == 0 then 1 else asked n x (k + 2) d b)
    else 0
-- where the next line from i on starts that has no partner in k .. f - 1; e if there is none
def lone : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e, k, f => i
  | n + 1, x, c, i, e, k, f =>
    if !(i < e) then i else
    let j : UInt64 := lineEnd (len' x) x i e
    let p : UInt64 := fieldStart (len' x) x c i j
    if found (len' x) x c p (fieldEnd (len' x) x c p j) k f == 0 then i else lone n x c (nextLine j e) e k f
-- the line at i without partner, as it is written
def alone (x : List UInt8) (c i e : UInt64) (o : List UInt8) : List UInt8 :=
  let j : UInt64 := lineEnd (len' x) x i e
  let p : UInt64 := fieldStart (len' x) x c i j
  let q : UInt64 := fieldEnd (len' x) x c p j
  put (rest (len' x) x c 0 q j (copy (len' x) x p q o)) 10
def after (x : List UInt8) (i e : UInt64) : UInt64 := nextLine (lineEnd (len' x) x i e) e
-- is the key of the line at k before that of the line at i
def sooner (x : List UInt8) (c i e k f : UInt64) : UInt64 :=
  let j : UInt64 := lineEnd (len' x) x i e
  let p : UInt64 := fieldStart (len' x) x c i j
  let l : UInt64 := lineEnd (len' x) x k f
  let r : UInt64 := fieldStart (len' x) x c k l
  if order (len' x) x r (fieldEnd (len' x) x c r l) p (fieldEnd (len' x) x c p j) == 0 then 1 else 0
-- the lines without a partner of both files, merged by their keys: i .. e - 1 is the first file, k .. f - 1 the second; a and b are where they start
def merged : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, i, a, e, k, b, f, o => o
  | n + 1, x, c, i, a, e, k, b, f, o =>
    let i1 : UInt64 := lone (len' x) x c i e b f
    let k1 : UInt64 := lone (len' x) x c k f a e
    if i1 < e && (!(k1 < f) || sooner x c i1 e k1 f == 0) then merged n x c (after x i1 e) a e k1 b f (alone x c i1 e o)
    else if k1 < f then merged n x c i1 a e (after x k1 f) b f (alone x c k1 f o)
    else o
def optVal (x : List UInt8) (q : UInt64) : UInt64 := (optOf x 0 0x766174 q).val
-- the value at p is the one character it has; 0: it has not one
def single (x : List UInt8) (p : UInt64) : UInt64 := if rd x p == 0 || rd x (p + 1) != 0 then 0 else rd x p
def m (x : List UInt8) : List UInt8 :=
  let b : UInt64 := argsEnd x
  if (optOf x 0 0x766174 0).ops != b then put [] 1 else
  let c : UInt64 := if optVal x 116 == 0 then 256 else single x (optVal x 116)
  let a : UInt64 := if optVal x 97 == 0 then 49 else single x (optVal x 97)
  let u : UInt64 := if optVal x 118 == 0 then 1000 else single x (optVal x 118)
  if c == 0 || a != 49 || u != 1000 && u != 49 && u != 50 || optVal x 97 != 0 && optVal x 118 != 0 then put [] 1 else
  let e : UInt64 := b + 4 + size x b
  let f : UInt64 := e + 4 + size x e
  let g := getAll (len' x) x 1 b 0 0x50000200000000 0 bnew
  if optVal x 97 == 0 && u != 1000 && asked (len' x) x 0 49 g.b == 1 && asked (len' x) x 0 50 g.b == 1 then merged (len' x) x c (b + 4) (b + 4) e (e + 4) (e + 4) f (put [] 0) else
  if u == 50 then go (len' x) x c 0 1 (e + 4) f (b + 4) e (put [] 0) else go (len' x) x c (if u == 1000 then 1 else 0) (if u == 49 || optVal x 97 != 0 then 1 else 0) (b + 4) e (e + 4) f (put [] 0)
