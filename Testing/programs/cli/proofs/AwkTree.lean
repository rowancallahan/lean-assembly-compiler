-- uses: Longest Reading Print Text OptSpec
/-! ## awk: numbers and trees, what the other two files speak of
### Numbers
This awk calculates with whole numbers from -2^53 to 2^53. There real awks, which use floating point, are exact too. Everything else stops the run with a reason. Only this part knows what a number is; the rest calls it. -/
/-- a text in this file as bytes; all of them are ASCII -/
def txt (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)
/-- why a run stops -/
inductive Reason where
  | program
  | notWhole (what : Bytes)
  | large (what : Bytes)
  | zero
  | field
  | format
  | pattern
  | steps
def Reason.text : Reason → Bytes
  | .program => txt "the program is wrong, or it uses something that this awk does not have"
  | .notWhole w => w ++ txt " is not a whole number; this awk calculates with whole numbers only"
  | .large w => w ++ txt " is too large; this awk calculates with whole numbers up to 2^53"
  | .zero => txt "division by zero"
  | .field => txt "there is no such field"
  | .format => txt "this format is wrong, or this awk does not have it"
  | .pattern => txt "this pattern is wrong"
  | .steps => txt "too many steps"
/-- more steps in one another than this stop the run; no real run gets there -/
def maxSteps : Nat := 2 ^ 40
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isBlank' (c : UInt8) : Bool := c == 32 || c == 9 || c == 10
def intText (n : Int) : Bytes := if n < 0 then 45 :: digits n.natAbs else digits n.natAbs
def inRange (n : Int) : Bool := n.natAbs ≤ 2 ^ 53
def checked (n : Int) (what : Bytes) : Except Reason Int := if inRange n then .ok n else .error (.large what)
/-- a decimal number as it is written: `m` · 10^`e`; `neg`: with a minus -/
structure Decimal where
  neg : Bool
  m : Nat
  e : Int
def valueOfDigits (l : Bytes) : Nat := l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
/-- the digits behind a point, and what follows -/
def pointOf : Bytes → Bytes × Bytes
  | 46 :: r => (r.takeWhile isDigit, r.dropWhile isDigit)
  | r => ([], r)
def signOf : Bytes → Bool × Bytes
  | 45 :: d => (true, d)
  | 43 :: d => (false, d)
  | d => (false, d)
/-- an exponent: is there a minus, its digits, and what follows -/
def expOf : Bytes → Option (Bool × Bytes × Bytes)
  | c :: r => if c = 101 ∨ c = 69 then (if (signOf r).2.takeWhile isDigit = [] then none else some ((signOf r).1, (signOf r).2.takeWhile isDigit, (signOf r).2.dropWhile isDigit)) else none
  | [] => none
def expVal (k : Int) : Option (Bool × Bytes × Bytes) → Int
  | none => k
  | some (neg, d, _) => if neg then k - valueOfDigits d else k + valueOfDigits d
def behind (r : Bytes) : Option (Bool × Bytes × Bytes) → Bytes
  | none => r
  | some (_, _, r') => r'
/-- the longest number at the start of the text, and what is behind it; `none`: there is none -/
def unsigned (l : Bytes) : Option (Nat × Int × Bytes) :=
  let a := l.takeWhile isDigit; let p := pointOf (l.dropWhile isDigit)
  if a = [] ∧ p.1 = [] then none else some (valueOfDigits (a ++ p.1), expVal (-(p.1.length : Int)) (expOf p.2), behind p.2 (expOf p.2))
/-- the same behind blanks and a sign -/
def decimal (l : Bytes) : Option (Decimal × Bytes) :=
  let l := l.dropWhile isBlank'
  (unsigned (signOf l).2).map fun (m, e, r) => (⟨(signOf l).1, m, e⟩, r)
/-- the whole number, without what stands behind the point; `none`: too large. `exact`: nothing was cut off -/
def Decimal.whole (d : Decimal) : Option (Int × Bool) :=
  if d.m = 0 then some (0, true) else
  if 0 ≤ d.e then (if 20 < d.e then none else let n := d.m * 10 ^ d.e.natAbs; if n ≤ 2 ^ 53 then some (if d.neg then -n else n, true) else none) else
  if (digits d.m).length ≤ d.e.natAbs then some (0, false) else
  let n := d.m / 10 ^ d.e.natAbs
  if n ≤ 2 ^ 53 then some (if d.neg then -n else n, d.m % 10 ^ d.e.natAbs = 0) else none
/-- the number that a text begins with, 0 if it begins with none; `cut`: digits behind the point may be cut off -/
def textNum (cut : Bool) (l : Bytes) : Except Reason Int := match decimal l with
  | none => .ok 0
  | some (d, r) => match d.whole with
    | none => .error (.large (l.take (l.length - r.length)))
    | some (n, exact) => if exact || cut then .ok n else .error (.notWhole (l.take (l.length - r.length)))
/-- the text is a number, with blanks around it -/
def looksNumber (l : Bytes) : Bool := match decimal l with
  | some (_, r) => r.all isBlank'
  | none => false
inductive Op where
  | add
  | sub
  | mul
  | div
  | mod
  | pow
deriving DecidableEq
def Op.text : Op → Bytes
  | .add => txt " + "
  | .sub => txt " - "
  | .mul => txt " * "
  | .div => txt " / "
  | .mod => txt " % "
  | .pow => txt " ^ "
def compute (o : Op) (a b : Int) : Except Reason Int :=
  let what := intText a ++ o.text ++ intText b
  match o with
  | .add => checked (a + b) what
  | .sub => checked (a - b) what
  | .mul => checked (a * b) what
  | .div => if b = 0 then .error .zero else if a.tmod b = 0 then .ok (a.tdiv b) else .error (.notWhole what)
  | .mod => if b = 0 then .error .zero else .ok (a.tmod b)
  | .pow =>
    if b < 0 then (if a = 1 then .ok 1 else if a = -1 then .ok (if b % 2 = 0 then 1 else -1) else if a = 0 then .error .zero else .error (.notWhole what)) else
    if a = 0 ∨ a = 1 then .ok (if b = 0 then 1 else a) else if a = -1 then .ok (if b % 2 = 0 then 1 else -1) else
    if 53 < b then .error (.large what) else checked (a ^ b.natAbs) what

/-! ### Trees -/
inductive Cmp where
  | lt
  | le
  | eq
  | ne
  | ge
  | gt
deriving DecidableEq
inductive Expr where
  | num (n : Int)
  | str (s : Bytes)
  | ere (p : Pat)
  | name (s : Bytes)
  | index (a : Bytes) (i : List Expr)
  | field (e : Expr)
  | assign (o : Option Op) (x e : Expr)
  /-- `++x` (`pre`), `x++`; `by'` is 1 or -1 -/
  | incr (pre : Bool) (by' : Int) (x : Expr)
  | cond (c a b : Expr)
  | or (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)
  | isIn (i : List Expr) (a : Bytes)
  | fits (no : Bool) (a p : Expr)
  | cmp (o : Cmp) (a b : Expr)
  | cat (a b : Expr)
  | calc' (o : Op) (a b : Expr)
  | neg (a : Expr)
  | pos (a : Expr)
  /-- `(x)`: nothing can be assigned to it -/
  | paren (a : Expr)
  | call (f : String) (args : List Expr)
inductive Stmt where
  | print (es : List Expr)
  | printf (es : List Expr)
  | expr (e : Expr)
  | block (l : List Stmt)
  | ite (c : Expr) (a b : Stmt)
  /-- before each round `c`, behind it `s`, also after `continue` -/
  | loop (c : Expr) (b s : Stmt)
  | doWhile (b : Stmt) (c : Expr)
  | forIn (x a : Bytes) (b : Stmt)
  | brk
  | cont
  | next
  | exit (e : Option Expr)
  | delete (a : Bytes) (i : Option (List Expr))
/-- when a rule runs -/
inductive When where
  | begin
  | ends
  | always
  | expr (e : Expr)
  | range (a b : Expr)

structure Rule where
  when' : When
  act : Stmt
