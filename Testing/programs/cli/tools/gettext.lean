-- gettext [-eE] [-d DOMAIN] [DOMAIN] TEXT, or gettext -s [-n] [-eE] [-d DOMAIN] TEXT ..: the text itself, as if there is no
-- catalogue with translations; reading one needs files. -e: C escapes. -s: the texts with a blank between and a newline.
-- lib: Text Args Opts Lit Escape
-- stdin: no
-- args: count
-- status: first
-- the operands from p on, a blank between
def all : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, q, p, e, o => o
  | n + 1, x, q, p, e, o =>
    let o1 := said x q p o
    let r : UInt64 := argEnd (len' x) x p + 1
    if r < e then all n x q r e (put o1 32) else o1
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x736e4565 100 0).ops
  if p == 0 || !(p < e) then put [] 1 else
  let q : UInt64 := (optOf x 0x736e4565 100 101).val
  if (optOf x 0x736e4565 100 115).val != 0 then
    let o := all (len' x) x q p e (put [] 0)
    if (optOf x 0x736e4565 100 110).val != 0 then o else put o 10
  else
  let r : UInt64 := argEnd (len' x) x p + 1
  if !(r < e) then said x q p (put [] 0) else
  if argEnd (len' x) x r + 1 < e then put [] 1 else said x q r (put [] 0)
