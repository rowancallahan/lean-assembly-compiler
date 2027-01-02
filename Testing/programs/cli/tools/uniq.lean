-- uniq [-cdu] < FILE: equal lines in a row become one; -c with their number, -d only those with more than one, -u only those with one.
-- lib: Text Args Opts Print Same
-- stdin: yes
-- args: count
-- status: first
-- the line p .. q - 1, found k times
def emit (x : List UInt8) (c d u p q k : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 0 || k == 1 && d == 1 || 1 < k && u == 1 then o else
  if c == 1 then put (copy (len' x) x p q (put (decPad x k 7 o) 32)) 10 else put (copy (len' x) x p q o) 10
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, d, u, p, q, k, i, e, o => emit x c d u p q k o
  | n + 1, x, c, d, u, p, q, k, i, e, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      if k != 0 && same (len' x) x p q i j == 1 then go n x c d u p q (k + 1) (nextLine j e) e o
      else go n x c d u i j 1 (nextLine j e) e (emit x c d u p q k o)
    else emit x c d u p q k o
def flag (x : List UInt8) (q : UInt64) : UInt64 := if (optOf x 0x756463 0 q).val == 0 then 0 else 1
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  if (optOf x 0x756463 0 0).ops != e then put [] 1 else
  go (len' x) x (flag x 99) (flag x 100) (flag x 117) 0 0 0 e (len x) (put [] 0)
