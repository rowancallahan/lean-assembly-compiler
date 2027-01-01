-- wc as a step. The state: the numbers of lines, words and bytes, 8 bytes each, and 1 if we are in a word.
-- 1 if a word goes on behind the bytes i .. e - 1; w: before them
def inWord : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, w => w
  | n + 1, x, i, e, w =>
    if i < e then (if rd x i == 32 || 9 ≤ rd x i && rd x i ≤ 13 then inWord n x (i + 1) e 0 else if 32 < rd x i && rd x i < 127 then inWord n x (i + 1) e 1 else inWord n x (i + 1) e w) else w
def answer (x : List UInt8) (a b d : UInt64) : List UInt8 :=
  let l : UInt64 := if (optOf x 0x6d63776c 0 108).val == 0 then 0 else 1
  let w : UInt64 := if (optOf x 0x6d63776c 0 119).val == 0 then 0 else 1
  let c : UInt64 := if (optOf x 0x6d63776c 0 99).val == 0 then 0 else 1
  let k : UInt64 := if (optOf x 0x6d63776c 0 109).val == 0 then 0 else 1
  let q : UInt64 := l + w + c + k
  let n : UInt64 := if q == 0 then 1 else 0
  let z : UInt64 := if q == 1 then 1 else 7
  let o1 := col x (l + n) 1 z a []
  let o2 := col x (w + n) (if l + n == 0 then 1 else 0) z b o1
  let o3 := col x k (if l + w == 0 then 1 else 0) z d o2
  put (col x (c + n) (if l + w + k + n == 0 then 1 else 0) z d o3) 10
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := optOf x 0x6d63776c 0 0
  if g.ops != e then close x 0 1 [] else
  let p : UInt64 := pieceAt x e
  let s : UInt64 := if p == e + 5 then 0 else 1
  let a : UInt64 := if s == 0 then 0 else word 8 x (e + 5)
  let b : UInt64 := if s == 0 then 0 else word 8 x (e + 13)
  let d : UInt64 := if s == 0 then 0 else word 8 x (e + 21)
  let w : UInt64 := if s == 0 then 0 else rd x (e + 29)
  if rd x e == 1 then close x 0 0 (answer x a b d) else
  let a1 : UInt64 := newlines (len' x) x p (len x) a
  let b1 : UInt64 := wordCount (len' x) x p (len x) w b
  let w1 : UInt64 := inWord (len' x) x p (len x) w
  close x 25 0 (put (putWord 8 x (d + (len x - p)) (putWord 8 x b1 (putWord 8 x a1 []))) w1)
