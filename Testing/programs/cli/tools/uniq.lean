-- uniq < FILE: a line equal to the line before it is left out.
-- stdin: yes
def cp : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cp n x (i + 1) e (put o (rd x i)) else o
-- 1 if the text i .. e - 1 is the text j .. d - 1
def eq : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => 0
  | n + 1, x, i, e, j, d =>
    if i < e then (if j < d then (if rd x i == rd x j then eq n x (i + 1) e (j + 1) d else 0) else 0) else if j < d then 0 else 1
-- p .. q - 1: the line before (none if q is 0 and p is 1), s: start of this line, i: here
-- the last line, if it has no newline
def ls (x : List UInt8) (p q s i : UInt64) (o : List UInt8) : List UInt8 :=
  if s < i then (if (if q < p then 0 else eq (len' x) x p q s i) == 1 then o else put (cp (len' x) x s i o) 10) else o
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, s, i, o => ls x p q s i o
  | n + 1, x, p, q, s, i, o =>
    if i < len x then
      if rd x i == 10 then
        (if (if q < p then 0 else eq (len' x) x p q s i) == 1 then go n x s i (i + 1) (i + 1) o else go n x s i (i + 1) (i + 1) (put (cp (len' x) x s i o) 10))
      else go n x p q s (i + 1) o
    else ls x p q s i o
def m (x : List UInt8) : List UInt8 := go (len' x) x 1 0 0 0 []
