-- fold [-bs] [-w N] < FILE: lines longer than N (80) columns are cut; -b: bytes, not columns; -s: behind the last blank that fits.
-- lib: Text Args Opts Num
-- stdin: yes
-- args: count
-- status: first
-- the column after the byte b
def next (y c b : UInt64) : UInt64 :=
  if y == 1 then c + 1 else if b == 8 then (if c == 0 then 0 else c - 1) else if b == 13 then 0 else if b == 9 then c + (8 - c % 8) else c + 1
-- where the line from s on ends: y: -b, z: -s, w: the width, i: here, c: the column, k: the place after the last blank
-- where a newline may be put, or s (without -b not before a backspace or a carriage return)
def cutAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, y, z, w, s, i, e, c, k => i
  | n + 1, x, y, z, w, s, i, e, c, k =>
    if i < e && rd x i != 10 then
      let d : UInt64 := next y c (rd x i)
      if w < d && s < i then (if z == 1 && s < k then k else i)
      else cutAt n x y z w s (i + 1) e d (if (rd x i == 32 || rd x i == 9) && (y == 1 || rd x (i + 1) != 8 && rd x (i + 1) != 13) then i + 1 else k)
    else i
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, z, w, s, e, o => o
  | n + 1, x, y, z, w, s, e, o =>
    if s < e then
      let j : UInt64 := cutAt (len' x) x y z w s s e 0 s
      if j < e then go n x y z w (if rd x j == 10 then j + 1 else j) e (put (copy (len' x) x s j o) 10) else copy (len' x) x s j o
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x7362 0x77 119
  let w : UInt64 := if p.val == 0 then 80 else num x p.val
  if p.ops != e || w == 0 || 1099511627776 < w then put [] 1 else
  go (len' x) x (if (optOf x 0x7362 0x77 98).val == 0 then 0 else 1) (if (optOf x 0x7362 0x77 115).val == 0 then 0 else 1) w e (len x) (put [] 0)
