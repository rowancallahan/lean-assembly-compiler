-- 1 if the byte b is one of the up to 8 letters packed in s
def inSet : Nat → UInt64 → UInt64 → UInt64
  | 0, s, b => 0
  | n + 1, s, b => if s == 0 then 0 else if s &&& 255 == b then 1 else inSet n (s >>> 8) b
-- where the operands start (0: a wrong option), and where the value of one option is (0: not given)
structure Opt where
  ops : UInt64
  val : UInt64
-- the options in the bytes i .. e - 1, as getopt reads them: letters f without a value, letters w with one. q is the letter to look for, r its value so far, s is 1 inside an argument
def getOpt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Opt
  | 0, x, i, e, f, w, q, s, r => { ops := 0, val := r }
  | n + 1, x, i, e, f, w, q, s, r =>
    if s == 0 then
      (if i < e && rd x i == 45 && rd x (i + 1) != 0 then
        (if rd x (i + 1) == 45 && rd x (i + 2) == 0 then { ops := i + 3, val := r } else getOpt n x (i + 1) e f w q 1 r)
      else { ops := i, val := r })
    else if rd x i == 0 then getOpt n x (i + 1) e f w q 0 r
    else if inSet 8 f (rd x i) == 1 then getOpt n x (i + 1) e f w q 1 (if rd x i == q then i else r)
    else if inSet 8 w (rd x i) == 1 then
      let p : UInt64 := if rd x (i + 1) == 0 then i + 2 else i + 1
      if p < e then getOpt n x (argEnd (len' x) x p + 1) e f w q 0 (if rd x i == q then p else r) else { ops := 0, val := r }
    else { ops := 0, val := r }
def optOf (x : List UInt8) (f w q : UInt64) : Opt := getOpt (len' x) x 1 (argsEnd x) f w q 0 0
