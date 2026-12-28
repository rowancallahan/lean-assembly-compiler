-- tee < FILE: stdin to stdout. It can't write files: an operand gives status 1, as a file that can't be created does. Options -a, -i.
-- lib: Text Args Opts
-- stdin: yes
-- args: count
-- status: first
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x6961 0 0
  if p.ops == 0 then put [] 1 else copy (len' x) x e (len x) (put [] (if p.ops == e then 0 else 1))
