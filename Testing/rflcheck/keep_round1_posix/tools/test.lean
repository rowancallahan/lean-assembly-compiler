-- test EXPRESSION: strings (-n -z = ==  != < >, byte order), whole numbers (-eq -ne -lt -le -gt -ge), `!` and `( )`, up to 4 arguments. No questions about files.
-- lib: Text Args Num Lit Int
-- stdin: no
-- args: count
-- status: first
-- all of these: 0 yes, 1 no, 2 wrong
def turn (a : UInt64) : UInt64 := if a == 2 then 2 else 1 - a
def yes (a : UInt64) : UInt64 := if a == 1 then 0 else 1
def one (x : List UInt8) (p : UInt64) : UInt64 := if rd x p == 0 then 1 else 0
def two (x : List UInt8) (p q : UInt64) : UInt64 :=
  if isArg 8 x p 0x21 == 1 then turn (one x q) else if isArg 8 x p 0x6e2d == 1 then one x q else if isArg 8 x p 0x7a2d == 1 then turn (one x q) else 2
-- 1 if the arguments at p and q are equal
def sameArg : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, q => 0
  | n + 1, x, p, q => if rd x p != rd x q then 0 else if rd x p == 0 then 1 else sameArg n x (p + 1) (q + 1)
-- 1 if the argument at p comes before the one at q, byte by byte
def before : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, q => 0
  | n + 1, x, p, q => if rd x q == 0 then 0 else if rd x p < rd x q then 1 else if rd x q < rd x p then 0 else before n x (p + 1) (q + 1)
-- the comparison at q of two numbers: 1 eq, 2 ne, 3 lt, 4 le, 5 gt, 6 ge, 0 none
def cmpOp (x : List UInt8) (q : UInt64) : UInt64 :=
  if isArg 8 x q 0x71652d == 1 then 1 else if isArg 8 x q 0x656e2d == 1 then 2 else if isArg 8 x q 0x746c2d == 1 then 3 else
  if isArg 8 x q 0x656c2d == 1 then 4 else if isArg 8 x q 0x74672d == 1 then 5 else if isArg 8 x q 0x65672d == 1 then 6 else 0
def cmpNum (k a b : UInt64) : UInt64 :=
  if a == 0 || b == 0 then 2 else
  if k == 1 then (if a == b then 0 else 1) else if k == 2 then (if a == b then 1 else 0) else if k == 3 then (if a < b then 0 else 1) else
  if k == 4 then (if a ≤ b then 0 else 1) else if k == 5 then (if b < a then 0 else 1) else (if b ≤ a then 0 else 1)
def three (x : List UInt8) (p q r : UInt64) : UInt64 :=
  if isArg 8 x q 0x3d == 1 || isArg 8 x q 0x3d3d == 1 then yes (sameArg (len' x) x p r) else if isArg 8 x q 0x3d21 == 1 then sameArg (len' x) x p r else
  if isArg 8 x q 0x3c == 1 then yes (before 1099511627776 x p r) else if isArg 8 x q 0x3e == 1 then yes (before 1099511627776 x r p) else
  if cmpOp x q != 0 then cmpNum (cmpOp x q) (int x p) (int x r) else
  if isArg 8 x p 0x21 == 1 then turn (two x q r) else if isArg 8 x p 0x28 == 1 && isArg 8 x r 0x29 == 1 then one x q else 2
def m (x : List UInt8) : List UInt8 :=
  let p : UInt64 := 1
  let q : UInt64 := argEnd (len' x) x p + 1
  let r : UInt64 := argEnd (len' x) x q + 1
  let s : UInt64 := argEnd (len' x) x r + 1
  let k : UInt64 := rd x 0
  if k == 0 then put [] 1 else if k == 1 then put [] (one x p) else if k == 2 then put [] (two x p q) else if k == 3 then put [] (three x p q r) else
  if k != 4 then put [] 2 else
  if isArg 8 x p 0x21 == 1 then put [] (turn (three x q r s)) else if isArg 8 x p 0x28 == 1 && isArg 8 x s 0x29 == 1 then put [] (two x q r) else put [] 2
