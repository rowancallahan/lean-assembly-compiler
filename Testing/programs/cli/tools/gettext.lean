-- gettext [DOMAIN] TEXT: the text itself, as if there is no catalogue with translations; reading one needs files.
-- lib: Text Args Lit
-- stdin: no
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  let p : UInt64 := if rd x 0 == 1 then 1 else argEnd (len' x) x 1 + 1
  if rd x 0 == 1 || rd x 0 == 2 then copy (len' x) x p (argEnd (len' x) x p) (put [] 0) else put [] 1
