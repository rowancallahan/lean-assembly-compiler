-- the argument at i with C escapes: \\ \a \b \f \n \r \t \v and \N, \NN, \NNN (octal). A `\` before anything else stays
def isOct (c : UInt64) : UInt64 := if 48 <= c && c <= 55 then 1 else 0
def letterOf (d : UInt64) : UInt64 :=
  if d == 92 then 92 else if d == 97 then 7 else if d == 98 then 8 else if d == 102 then 12 else if d == 110 then 10 else
  if d == 114 then 13 else if d == 116 then 9 else if d == 118 then 11 else 0
def escape : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o =>
    let c : UInt64 := rd x i
    if c == 0 then o else
    if c != 92 then escape n x (i + 1) (put o c) else
    let d : UInt64 := rd x (i + 1)
    if isOct d == 1 then
      let e : UInt64 := rd x (i + 2)
      if isOct e == 0 then escape n x (i + 2) (put o (d - 48)) else
      let f : UInt64 := rd x (i + 3)
      if isOct f == 0 then escape n x (i + 3) (put o ((d - 48) * 8 + (e - 48))) else
      escape n x (i + 4) (put o (((d - 48) * 8 + (e - 48)) * 8 + (f - 48)))
    else if letterOf d == 0 then escape n x (i + 1) (put o 92) else escape n x (i + 2) (put o (letterOf d))
-- the argument at p, with escapes if q is not 0
def said (x : List UInt8) (q p : UInt64) (o : List UInt8) : List UInt8 :=
  if q != 0 then escape 1099511627776 x p o else copy (len' x) x p (argEnd (len' x) x p) o
