-- grep WORD < FILE: the lines that contain WORD, as `grep -aF WORD`. No patterns yet.
-- stdin: yes
-- empty: 1
-- 1 if the word (from 0 up to its 0 byte) stands at position j
def hit : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 0
  | n + 1, x, i, j =>
    if rd x i == 0 then 1 else if j < len x then (if rd x i == rd x j then hit n x (i + 1) (j + 1) else 0) else 0
-- the end of the word
def wd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i else wd n x (i + 1)
-- bytes i to e - 1
def cp : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cp n x (i + 1) e (put o (rd x i)) else o
-- s: start of the line, i: here, f: 1 if the word was in this line
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, i, f, o => o
  | n + 1, x, s, i, f, o =>
    let g := if f == 1 then 1 else hit (len' x) x 0 i;
    if i < len x then
      if rd x i == 10 then
        (if g == 1 then go n x (i + 1) (i + 1) 0 (put (cp (len' x) x s i o) 10) else go n x (i + 1) (i + 1) 0 o)
      else go n x s (i + 1) g o
    else if s < i then (if g == 1 then put (cp (len' x) x s i o) 10 else o) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x (wd (len' x) x 0 + 1) (wd (len' x) x 0 + 1) 0 []
