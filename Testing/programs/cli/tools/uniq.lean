-- uniq [-cdu] [-f N] [-s N] < FILE: equal lines in a row become one (the first is written); -c with their number, -d only those
-- with more than one, -u only those with one. Compared are the lines without their first N fields (-f) and then N bytes (-s).
-- lib: Text Args Opts Num Skip Print Same
-- stdin: yes
-- args: count
-- status: first
-- the line p .. q - 1, found k times
def emit (x : List UInt8) (c d u p q k : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 0 || k == 1 && d == 1 || 1 < k && u == 1 then o else
  if c == 1 then put (copy (len' x) x p q (put (decPad x k 7 o) 32)) 10 else put (copy (len' x) x p q o) 10
-- past the blanks (w = 0) or past what is no blank (w = 1)
def over : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, w => i
  | n + 1, x, i, e, w => if i < e && (if rd x i == 32 || rd x i == 9 then w == 0 else w == 1) then over n x (i + 1) e w else i
-- past f fields: each is blanks and then what is no blank
def fields : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, f => i
  | n + 1, x, i, e, f =>
    if f == 0 then i else if i < e then fields n x (over (len' x) x (over (len' x) x i e 0) e 1) e (f - 1) else i
-- where the part of the line i .. e - 1 that is compared starts
def keyAt (x : List UInt8) (i e f s : UInt64) : UInt64 := skipBytes (fields (len' x) x i e f) e s
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, d, u, f, s, p, q, k, i, e, o => emit x c d u p q k o
  | n + 1, x, c, d, u, f, s, p, q, k, i, e, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      if k != 0 && same (len' x) x (keyAt x p q f s) q (keyAt x i j f s) j == 1 then go n x c d u f s p q (k + 1) (nextLine j e) e o
      else go n x c d u f s i j 1 (nextLine j e) e (emit x c d u p q k o)
    else emit x c d u p q k o
def flag (x : List UInt8) (q : UInt64) : UInt64 := if (optOf x 0x756463 0x7366 q).val == 0 then 0 else 1
-- the number of the option q, 0 without it
def amount (x : List UInt8) (q : UInt64) : UInt64 :=
  let v : UInt64 := (optOf x 0x756463 0x7366 q).val
  if v == 0 then 0 else num x v
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  if (optOf x 0x756463 0x7366 0).ops != e then put [] 1 else
  let f : UInt64 := amount x 102
  let s : UInt64 := amount x 115
  if 1099511627776 < f || 1099511627776 < s then put [] 1 else
  go (len' x) x (flag x 99) (flag x 100) (flag x 117) f s 0 0 0 e (len x) (put [] 0)
