-- sortcol: the first line is a column, 1 to 9; the lines behind it, each with its newline, come out sorted by that column (words with one space between them), equal ones in their order.
-- An insertion sort: the output so far is read again for every line.  The input `x` stands in front of the list that was built, `o`.
def eolX : Nat → List UInt8 → UInt64 → UInt64
  | 0, _, i => i
  | n + 1, x, i => if i < len x then (if rd x i == 10 then i else eolX n x (i + 1)) else i
def colX : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, _, _, i => i
  | n + 1, x, k, i => if k == 0 || rd x i == 10 || len x ≤ i then i else colX n x (if rd x i == 32 then k - 1 else k) (i + 1)
def eolO : Nat → List UInt8 → List UInt8 → UInt64 → UInt64
  | 0, _, _, i => i
  | n + 1, x, o, i => if i < len o then (if rd o i == 10 then i else eolO n x o (i + 1)) else i
def colO : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, i => i
  | n + 1, x, o, k, i => if k == 0 || rd o i == 10 || len o ≤ i then i else colO n x o (if rd o i == 32 then k - 1 else k) (i + 1)
-- a byte of a word, 0 behind it
def ch (b : UInt64) : UInt64 := if b == 32 || b == 10 then 0 else b
-- 1: the word at i of the input is smaller than the one at j of the output
def less : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, _ => 0
  | n + 1, x, o, i, j =>
    let a := ch (rd x i);
    let b := ch (rd o j);
    if a < b then 1 else if b < a then 0 else if a == 0 then 0 else less n x o (i + 1) (j + 1)
-- the place in the output for the line at i
def place : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, _, p => p
  | n + 1, x, o, k, c, p => if p < len o then (if less (len' x) x o c (colO (len' o) x o k p) == 1 then p else place n x o k c (eolO (len' o) x o p + 1)) else p
def copyX : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, _, q => q
  | n + 1, x, i, e, q => if i < e then copyX n x (i + 1) e (put q (rd x i)) else q
def copyO : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, _, _, q => q
  | n + 1, x, o, i, e, q => if i < e then copyO n x o (i + 1) e (put q (rd o i)) else q
def ins (x : List UInt8) (o : List UInt8) (k i e : UInt64) : List UInt8 :=
  let p := place (len' o) x o k (colX (len' x) x k i) 0;
  copyO (len' o) x o p (len o) (copyX (len' x) x i e (copyO (len' o) x o 0 p []))
def sort : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, _, o => o
  | n + 1, x, k, i, o => if i < len x then (let e := eolX (len' x) x i + 1; sort n x k e (ins x o k i e)) else o
def m (x : List UInt8) : List UInt8 := sort (len' x) x (rd x 0 - 49) (eolX (len' x) x 0 + 1) []
