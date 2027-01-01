-- expand [-t TABLIST] < FILE: tabs become spaces, up to the next tab stop: every multiple of one number N (8), or the
-- stops of a list; behind the last stop a tab is one space.
-- lib: Text Args Opts Num Print Tabs
-- stdin: yes
-- args: count
-- status: first
-- t: the single number, or 0 and the list is at p
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, p, i, e, c, o => o
  | n + 1, x, t, p, i, e, c, o =>
    if i < e then
      let b : UInt64 := rd x i
      if b == 9 then
        let s : UInt64 := stopAfter x t p c
        if s == 0 then go n x t p (i + 1) e (c + 1) (put o 32)
        else go n x t p (i + 1) e s (fill 65536 x (s - c) 32 o)
      else go n x t p (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (put o b)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := optOf x 0 0x74 116
  if g.ops != e then put [] 1 else
  let v : UInt64 := g.val
  let k : UInt64 := if v == 0 then 1 else stopCount (len' x) x v 0 0
  if k == 0 then put [] 1 else
  let t : UInt64 := if v == 0 then 8 else if k == 1 then itemValue (len' x) x (nextItem (len' x) x v) (itemEnd (len' x) x (nextItem (len' x) x v)) 0 else 0
  go (len' x) x t v e (len x) 0 (put [] 0)
