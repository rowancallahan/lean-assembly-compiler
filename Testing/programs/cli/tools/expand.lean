-- expand [-t N] < FILE: tabs become spaces, up to the next column that is a multiple of N (8).
-- lib: Text Args Opts Num Print
-- stdin: yes
-- args: count
-- status: first
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, i, e, c, o => o
  | n + 1, x, t, i, e, c, o =>
    if i < e then
      let b : UInt64 := rd x i
      if b == 9 then go n x t (i + 1) e (c + (t - c % t)) (fill 4096 x (t - c % t) 32 o)
      else go n x t (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (put o b)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0 0x74 116
  let t : UInt64 := if p.val == 0 then 8 else num x p.val
  if p.ops != e || t == 0 || 4096 < t then put [] 1 else go (len' x) x t e (len x) 0 (put [] 0)
