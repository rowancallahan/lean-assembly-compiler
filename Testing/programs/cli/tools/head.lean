-- head [-n N | -c N] < FILE: the first N lines (10 if there is no option) or bytes.
-- lib: Text Args Opts Num Skip
-- stdin: yes
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let n := optOf x 0 0x6e63 110
  let c := optOf x 0 0x6e63 99
  if n.ops != e || n.val != 0 && c.val != 0 then put [] 1 else
  let k : UInt64 := if n.val != 0 then num x n.val else if c.val != 0 then num x c.val else 10
  if 1099511627776 < k then put [] 1 else
  copy (len' x) x e (if c.val == 0 then skipLines (len' x) x e (len x) k else skipBytes e (len x) k) (put [] 0)
