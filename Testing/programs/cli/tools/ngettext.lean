-- ngettext [DOMAIN] ONE MANY N: ONE if N is 1, else MANY, as if there is no catalogue with translations.
-- lib: Text Args Num
-- stdin: no
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  let p : UInt64 := if rd x 0 == 3 then 1 else argEnd (len' x) x 1 + 1
  let q : UInt64 := argEnd (len' x) x p + 1
  let r : UInt64 := argEnd (len' x) x q + 1
  if rd x 0 == 3 || rd x 0 == 4 then (if num x r == 1 then copy (len' x) x p (q - 1) (put [] 0) else copy (len' x) x q (r - 1) (put [] 0)) else put [] 1
