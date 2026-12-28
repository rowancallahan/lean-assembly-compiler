-- nl [-b a|t|n] [-w N] [-s TEXT] [-v N] [-i N] < FILE: numbers the lines; not empty ones, unless -b a. Without the page signs `\:`.
-- lib: Text Args Opts Num Print
-- stdin: yes
-- args: count
-- status: first
-- b: 0 no line, 1 lines with text, 2 all
-- p .. q - 1 is TEXT; p is 0 for a tab
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, w, p, q, d, k, i, e, o => o
  | n + 1, x, b, w, p, q, d, k, i, e, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      if b == 2 || b == 1 && i < j then
        (if p == 0 then go n x b w p q d (k + d) (nextLine j e) e (put (copy (len' x) x i j (put (decPad x k w o) 9)) 10)
         else go n x b w p q d (k + d) (nextLine j e) e (put (copy (len' x) x i j (copy (len' x) x p q (decPad x k w o))) 10))
      else go n x b w p q d k (nextLine j e) e (put (copy (len' x) x i j (fill (len' x) x (if p == 0 then 1 else q - p) 32 (fill 4096 x w 32 o))) 10)
    else o
def value (x : List UInt8) (q d : UInt64) : UInt64 :=
  let p := optOf x 0 0x6976737762 q
  if p.val == 0 then d else num x p.val
-- which lines: 3 if it is not a, t or n
def style (x : List UInt8) (p : UInt64) : UInt64 :=
  if p == 0 then 1 else if rd x p == 0 || rd x (p + 1) != 0 then 3 else if rd x p == 97 then 2 else if rd x p == 116 then 1 else if rd x p == 110 then 0 else 3
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let s := optOf x 0 0x6976737762 115
  let b : UInt64 := style x (optOf x 0 0x6976737762 98).val
  let w : UInt64 := value x 119 6
  let v : UInt64 := value x 118 1
  let d : UInt64 := value x 105 1
  if s.ops != e || b == 3 || w == 0 || 4096 < w || 1099511627776 < v || 1073741824 < d then put [] 1 else
  go (len' x) x b w s.val (argEnd (len' x) x s.val) d v e (len x) (put [] 0)
