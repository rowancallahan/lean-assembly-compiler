-- ngettext [-eE] [-d DOMAIN] [DOMAIN] ONE MANY N: ONE if N is 1, else MANY, as if there is no catalogue with translations.
-- N is read as strtoul reads it: blanks and `+` may stand in front. -e: C escapes.
-- lib: Text Args Opts Lit Num Escape
-- stdin: no
-- args: count
-- status: first
-- behind the blanks at i
def blanks : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 32 || 9 <= rd x i && rd x i <= 13 then blanks n x (i + 1) else i
def chosen (x : List UInt8) (q a b c : UInt64) : List UInt8 :=
  let i : UInt64 := blanks 1099511627776 x c
  let j : UInt64 := if rd x i == 43 then i + 1 else i
  if num x j == 1 then said x q a (put [] 0) else said x q b (put [] 0)
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x4565 100 0).ops
  if p == 0 || !(p < e) then put [] 1 else
  let q : UInt64 := argEnd (len' x) x p + 1
  if !(q < e) then put [] 1 else
  let r : UInt64 := argEnd (len' x) x q + 1
  if !(r < e) then put [] 1 else
  let s : UInt64 := argEnd (len' x) x r + 1
  let f : UInt64 := (optOf x 0x4565 100 101).val
  if !(s < e) then chosen x f p q r else
  if argEnd (len' x) x s + 1 < e then put [] 1 else chosen x f q r s
