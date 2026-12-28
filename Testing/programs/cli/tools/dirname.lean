-- dirname NAME: the path without its last name.
-- lib: Text Args Path
-- stdin: no
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 != 1 then put [] 1 else
  let d : UInt64 := argEnd (len' x) x 1
  let e : UInt64 := noSlash (len' x) x 1 d
  if e == 1 then (if d == 1 then put (put (put [] 0) 46) 10 else put (put (put [] 0) 47) 10) else
  let s : UInt64 := lastName (len' x) x 1 e
  if s == 1 then put (put (put [] 0) 46) 10 else
  let c : UInt64 := noSlash (len' x) x 1 s
  if c == 1 then put (put (put [] 0) 47) 10 else put (copy (len' x) x 1 c (put [] 0)) 10
