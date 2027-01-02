-- printf FORMAT [ARG ..]: %s %c %d %i %% without a width, and \a \b \f \n \r \t \v \\ \" \ooo. The format is used again as long as there are arguments. A wrong format or number: status 1 and no output.
-- lib: Text Args Print Num Lit Int
-- stdin: no
-- args: count
-- status: first
def oct (b : UInt64) : UInt64 := if 48 ≤ b && b ≤ 55 then 1 else 0
-- what the letter b means after a backslash; 0: nothing
def escape (b : UInt64) : UInt64 :=
  if b == 97 then 7 else if b == 98 then 8 else if b == 102 then 12 else if b == 110 then 10 else if b == 114 then 13 else if b == 116 then 9 else if b == 118 then 11 else if b == 92 || b == 34 then b else 0
-- how many digits of an octal number of at most 3 there are at i
def octs (x : List UInt8) (i : UInt64) : UInt64 := if oct (rd x i) == 0 then 0 else if oct (rd x (i + 1)) == 0 then 1 else if oct (rd x (i + 2)) == 0 then 2 else 3
-- one piece of the format at i: how long it is, and what: a byte, 256 %s, 257 %c, 258 %d, 259 wrong
def pieceLen (x : List UInt8) (i : UInt64) : UInt64 :=
  if rd x i == 37 then 2 else if rd x i != 92 then 1 else if octs x (i + 1) != 0 then octs x (i + 1) + 1 else if escape (rd x (i + 1)) != 0 then 2 else 1
def piece (x : List UInt8) (i : UInt64) : UInt64 :=
  let b : UInt64 := rd x (i + 1)
  if rd x i == 37 then (if b == 115 then 256 else if b == 99 then 257 else if b == 100 || b == 105 then 258 else if b == 37 then 37 else 259) else
  if rd x i != 92 then rd x i else
  let k : UInt64 := octs x (i + 1)
  let c : UInt64 := b - 48
  if k == 1 then c else if k == 2 then c * 8 + (rd x (i + 2) - 48) else if k == 3 then ((c * 8 + (rd x (i + 2) - 48)) * 8 + (rd x (i + 3) - 48)) &&& 255 else
  if escape b != 0 then escape b else 92
-- the number at a as `int` gives it; nothing is 0; no zeros in front, they mean octal in C
def value (x : List UInt8) (a e : UInt64) : UInt64 :=
  if !(a < e) || rd x a == 0 then 2199023255552 else
  let j : UInt64 := if rd x a == 45 || rd x a == 43 then a + 1 else a
  if rd x j == 48 && rd x (j + 1) != 0 then 0 else int x a
def after (x : List UInt8) (a e : UInt64) : UInt64 := if a < e then argEnd (len' x) x a + 1 else a
-- the next argument after the format at i has been used once; 0 if something is wrong
def next : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, a, e => a
  | n + 1, x, i, a, e =>
    if rd x i == 0 then a else
    let t : UInt64 := piece x i
    if t < 256 then next n x (i + pieceLen x i) a e else
    if t == 259 || t == 258 && value x a e == 0 then 0 else next n x (i + pieceLen x i) (after x a e) e
def signed (x : List UInt8) (t : UInt64) (o : List UInt8) : List UInt8 := if t < 2199023255552 then dec 20 x (2199023255552 - t) (put o 45) else dec 20 x (t - 2199023255552) o
def once : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, e, o => o
  | n + 1, x, i, a, e, o =>
    if rd x i == 0 then o else
    let t : UInt64 := piece x i
    if t < 256 then once n x (i + pieceLen x i) a e (put o t) else
    once n x (i + pieceLen x i) (after x a e) e
      (if t == 256 then copy (len' x) x a (if a < e then argEnd (len' x) x a else a) o else if t == 257 then put o (if a < e then rd x a else 0) else signed x (value x a e) o)
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, f, a, e, o => o
  | n + 1, x, f, a, e, o =>
    let b : UInt64 := next (len' x) x f a e
    if b == 0 then put [] 1 else if b == a || b == e then once (len' x) x f a e o else go n x f b e (once (len' x) x f a e o)
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let f : UInt64 := if isArg 8 x 1 0x2d2d == 1 then 4 else 1
  if f < e then go (len' x) x f (argEnd (len' x) x f + 1) e (put [] 0) else put [] 1
