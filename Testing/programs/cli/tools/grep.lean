-- grep [-F] [-vcixnq] WORD < FILE: the lines that contain WORD, as `grep -F`. No patterns: those are in glob.
-- lib: Text Args Opts Print
-- stdin: yes
-- args: count
-- status: first
-- a capital letter is the small one, if u is 1
def low (u c : UInt64) : UInt64 := if u == 1 && 65 ≤ c && c ≤ 90 then c + 32 else c
-- 1 if the word p .. q - 1 stands at i, before e
def wordAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, u, p, q, i, e => if p < q then 0 else 1
  | n + 1, x, u, p, q, i, e => if p < q then (if i < e && low u (rd x p) == low u (rd x i) then wordAt n x u (p + 1) q (i + 1) e else 0) else 1
-- 1 if it stands anywhere in i .. e - 1
def wordIn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, u, p, q, i, e => wordAt (len' x) x u p q i e
  | n + 1, x, u, p, q, i, e => if wordAt (len' x) x u p q i e == 1 then 1 else if i < e then wordIn n x u p q (i + 1) e else 0
-- 1 if the line i .. e - 1 is wanted; u: -i, w: -x, v: -v
def wanted (x : List UInt8) (u w v p q i e : UInt64) : UInt64 :=
  let f : UInt64 := if w == 1 then (if e - i == q - p then wordAt (len' x) x u p q i e else 0) else wordIn (len' x) x u p q i e
  if f == v then 0 else 1
def tally : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, u, w, v, p, q, i, e, a => a
  | n + 1, x, u, w, v, p, q, i, e, a =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      tally n x u w v p q (nextLine j e) e (a + wanted x u w v p q i j)
    else a
-- k: the line's number, g is 1 if it is printed
def show1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, u, w, v, p, q, i, e, k, g, o => o
  | n + 1, x, u, w, v, p, q, i, e, k, g, o =>
    if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      if wanted x u w v p q i j == 1 then
        (if g == 1 then show1 n x u w v p q (nextLine j e) e (k + 1) g (put (copy (len' x) x i j (put (dec 20 x k o) 58)) 10)
         else show1 n x u w v p q (nextLine j e) e (k + 1) g (put (copy (len' x) x i j o) 10))
      else show1 n x u w v p q (nextLine j e) e (k + 1) g o
    else o
def flag (x : List UInt8) (q : UInt64) : UInt64 := if (optOf x 0x46716e78696376 0 q).val == 0 then 0 else 1
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x46716e78696376 0 0).ops
  if p == 0 || p == e then put [] 2 else
  let q : UInt64 := argEnd (len' x) x p
  if q + 1 != e || lineEnd (len' x) x p q != q then put [] 2 else
  let u := flag x 105
  let w := flag x 120
  let v := flag x 118
  let a := tally (len' x) x u w v p q e (len x) 0
  let s : UInt64 := if a == 0 then 1 else 0
  if flag x 113 == 1 then put [] s else
  if flag x 99 == 1 then put (dec 20 x a (put [] s)) 10 else
  show1 (len' x) x u w v p q e (len x) 1 (flag x 110) (put [] s)
