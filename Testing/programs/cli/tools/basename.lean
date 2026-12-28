-- basename NAME [SUFFIX]: the last name in a path; without the suffix, if that leaves something.
-- lib: Text Args Same Path
-- stdin: no
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 == 0 || 2 < rd x 0 then put [] 1 else
  let d : UInt64 := argEnd (len' x) x 1
  let e : UInt64 := noSlash (len' x) x 1 d
  if e == 1 then (if d == 1 then put (put [] 0) 10 else put (put (put [] 0) 47) 10) else
  let s : UInt64 := lastName (len' x) x 1 e
  let k : UInt64 := if rd x 0 == 1 then 0 else argEnd (len' x) x (d + 1) - (d + 1)
  let c : UInt64 := if k < e - s && same (len' x) x (e - k) e (d + 1) (d + 1 + k) == 1 then e - k else e
  put (copy (len' x) x s c (put [] 0)) 10
