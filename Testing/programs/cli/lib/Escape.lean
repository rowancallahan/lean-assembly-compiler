-- the argument at i with the escapes of C string literals: \\ \' \" \? \a \b \f \n \r \t \v, \N, \NN, \NNN (octal) and
-- \xH.. (hex, all digits that follow; the byte is the value modulo 256). A `\` before anything else stays.
-- An escape that makes the byte 0 ends the text, as in a C string
def isOct (c : UInt64) : UInt64 := if 48 <= c && c <= 55 then 1 else 0
def letterOf (d : UInt64) : UInt64 :=
  if d == 92 then 92 else if d == 97 then 7 else if d == 98 then 8 else if d == 102 then 12 else if d == 110 then 10 else
  if d == 114 then 13 else if d == 116 then 9 else if d == 118 then 11 else
  if d == 39 then 39 else if d == 34 then 34 else if d == 63 then 63 else 0
-- the value of a hex digit, 16 for another byte
def hexOf (c : UInt64) : UInt64 :=
  if 48 <= c && c <= 57 then c - 48 else if 97 <= c && c <= 102 then c - 87 else if 65 <= c && c <= 70 then c - 55 else 16
-- behind the hex digits at i
def hexEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if hexOf (rd x i) < 16 then hexEnd n x (i + 1) else i
def hexByte : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, v => v
  | n + 1, x, i, v => if hexOf (rd x i) < 16 then hexByte n x (i + 1) ((v * 16 + hexOf (rd x i)) &&& 255) else v
def escape : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o =>
    let c : UInt64 := rd x i
    if c == 0 then o else
    if c != 92 then escape n x (i + 1) (put o c) else
    let d : UInt64 := rd x (i + 1)
    if isOct d == 1 then
      let e : UInt64 := rd x (i + 2)
      if isOct e == 0 then (if (d - 48) &&& 255 == 0 then o else escape n x (i + 2) (put o (d - 48))) else
      let f : UInt64 := rd x (i + 3)
      let v : UInt64 := (d - 48) * 8 + (e - 48)
      if isOct f == 0 then (if v &&& 255 == 0 then o else escape n x (i + 3) (put o v)) else
      let w : UInt64 := v * 8 + (f - 48)
      if w &&& 255 == 0 then o else escape n x (i + 4) (put o w)
    else if d == 120 && hexOf (rd x (i + 2)) < 16 then
      let h : UInt64 := hexByte 1099511627776 x (i + 2) 0
      if h == 0 then o else escape n x (hexEnd 1099511627776 x (i + 2)) (put o h)
    else if letterOf d == 0 then escape n x (i + 1) (put o 92) else escape n x (i + 2) (put o (letterOf d))
-- the argument at p, with escapes if q is not 0
def said (x : List UInt8) (q p : UInt64) (o : List UInt8) : List UInt8 :=
  if q != 0 then escape 1099511627776 x p o else copy (len' x) x p (argEnd (len' x) x p) o
