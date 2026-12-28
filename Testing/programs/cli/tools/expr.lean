-- expr A, expr A OP B, expr '(' A ')': one operator: | & = != < <= > >= + - * / %. Whole numbers of less than 2^40 (2^32 for `*`).
-- lib: Text Args Print Num Lit Int Order
-- stdin: no
-- args: count
-- status: first
-- 1 for a word that belongs to the grammar: `(`, `)`, `+`
def special (x : List UInt8) (p : UInt64) : UInt64 := if isArg 8 x p 0x28 == 1 || isArg 8 x p 0x29 == 1 || isArg 8 x p 0x2b == 1 then 1 else 0
-- `int`, but a number has no `+` in front here
def whole (x : List UInt8) (p : UInt64) : UInt64 := if rd x p == 43 then 0 else int x p
-- 1 for the empty word and for 0
def null (x : List UInt8) (p : UInt64) : UInt64 := if rd x p == 0 || whole x p == 2199023255552 then 1 else 0
def word (x : List UInt8) (p : UInt64) : List UInt8 := put (copy (len' x) x p (argEnd (len' x) x p) (put [] (null x p))) 10
-- the number a, or its negative if s is 1
def answer (x : List UInt8) (s a : UInt64) : List UInt8 :=
  let o := put [] (if a == 0 then 1 else 0)
  put (dec 20 x a (if s == 1 && a != 0 then put o 45 else o)) 10
def neg (a : UInt64) : UInt64 := if a < 2199023255552 then 1 else 0
def mag (a : UInt64) : UInt64 := if a < 2199023255552 then 2199023255552 - a else a - 2199023255552
-- 0 less, 1 equal, 2 more: as numbers if both are
def cmpWords (x : List UInt8) (p r : UInt64) : UInt64 :=
  let a : UInt64 := whole x p
  let b : UInt64 := whole x r
  if a != 0 && b != 0 then (if a == b then 1 else if a < b then 0 else 2) else order (len' x) x p (argEnd (len' x) x p) r (argEnd (len' x) x r)
-- the comparison at q as the bits of the answers of `cmpWords` it says yes to, or 0
def cmpOp (x : List UInt8) (q : UInt64) : UInt64 :=
  if isArg 8 x q 0x3c == 1 then 1 else if isArg 8 x q 0x3d == 1 then 2 else if isArg 8 x q 0x3d3c == 1 then 3 else
  if isArg 8 x q 0x3e == 1 then 4 else if isArg 8 x q 0x3d21 == 1 then 5 else if isArg 8 x q 0x3d3e == 1 then 6 else 0
def math (x : List UInt8) (q a b : UInt64) : List UInt8 :=
  if a == 0 || b == 0 then put [] 2 else
  let s : UInt64 := if neg a == neg b then 0 else 1
  if isArg 8 x q 0x2b == 1 then (if a + b < 4398046511104 then answer x 1 (4398046511104 - (a + b)) else answer x 0 (a + b - 4398046511104)) else
  if isArg 8 x q 0x2d == 1 then (if a < b then answer x 1 (b - a) else answer x 0 (a - b)) else
  if isArg 8 x q 0x2a == 1 then (if 4294967296 ≤ mag a || 4294967296 ≤ mag b then put [] 2 else answer x s (mag a * mag b)) else
  if mag b == 0 then put [] 2 else
  if isArg 8 x q 0x2f == 1 then answer x s (mag a / mag b) else if isArg 8 x q 0x25 == 1 then answer x (neg a) (mag a % mag b) else put [] 2
def three (x : List UInt8) (p q r : UInt64) : List UInt8 :=
  if isArg 8 x p 0x28 == 1 && isArg 8 x r 0x29 == 1 then (if special x q == 1 then put [] 2 else word x q) else
  if special x p == 1 || special x r == 1 then put [] 2 else
  if isArg 8 x q 0x7c == 1 then (if null x p == 0 then word x p else if null x r == 0 then word x r else answer x 0 0) else
  if isArg 8 x q 0x26 == 1 then (if null x p == 0 && null x r == 0 then word x p else answer x 0 0) else
  if cmpOp x q != 0 then answer x 0 ((cmpOp x q >>> cmpWords x p r) &&& 1) else math x q (whole x p) (whole x r)
def m (x : List UInt8) : List UInt8 :=
  let q : UInt64 := argEnd (len' x) x 1 + 1
  if rd x 0 == 1 then (if special x 1 == 1 then put [] 2 else word x 1) else
  if rd x 0 == 3 then three x 1 q (argEnd (len' x) x q + 1) else put [] 2
