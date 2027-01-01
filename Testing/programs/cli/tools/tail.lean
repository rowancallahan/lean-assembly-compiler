-- tail [-n N | -c N] < FILE: the last N lines (10 if there is no option) or bytes; with +N, from line or byte N on.
-- -f is taken and changes nothing: the launcher (not proved) gives it only where there is nothing to wait for.
-- tail -r [-n N] < FILE: the lines last first, all of them or the last N.
-- lib: Text Args Opts Num Skip
-- stdin: yes
-- args: count
-- status: first
def lineCount : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then lineCount n x (nextLine (lineEnd (len' x) x i e) e) e (a + 1) else a
-- leave out all lines (or bytes, if b is 1) but the last k; if s is 1, those before number k
def rest (x : List UInt8) (b e s k : UInt64) : List UInt8 :=
  let t : UInt64 := if b == 0 then lineCount (len' x) x e (len x) 0 else len x - e
  let d : UInt64 := if s == 1 then (if k == 0 then 0 else k - 1) else if k < t then t - k else 0
  copy (len' x) x (if b == 0 then skipLines (len' x) x e (len x) d else skipBytes e (len x) d) (len x) (put [] 0)
-- the same with the number at p, which may have a sign
def signedRest (x : List UInt8) (b e p : UInt64) : List UInt8 :=
  let s : UInt64 := if rd x p == 43 then 1 else 0
  let k : UInt64 := num x (if s == 1 || rd x p == 45 then p + 1 else p)
  if 1099511627776 < k then put [] 1 else rest x b e s k
-- the lines before p, last first, k of them; p .. q is the end of a line read so far
def back : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, p, q, k, o => if k == 0 then o else copy (len' x) x s q o
  | n + 1, x, s, p, q, k, o =>
    if k == 0 then o
    else if p == s then copy (len' x) x s q o
    else if p < q && rd x (p - 1) == 10 then back n x s (p - 1) p (k - 1) (copy (len' x) x p q o)
    else back n x s (p - 1) q k o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let n := optOf x 0x7266 0x6e63 110
  let c := optOf x 0x7266 0x6e63 99
  let r := optOf x 0x7266 0x6e63 114
  if n.ops != e || n.val != 0 && c.val != 0 then put [] 1 else
  if r.val != 0 then
    (if c.val != 0 || n.val != 0 && (rd x n.val == 43 || rd x n.val == 45) then put [] 1 else
     let k : UInt64 := if n.val != 0 then num x n.val else 1099511627776
     if 1099511627776 < k then put [] 1 else back (len' x) x e (len x) (len x) k (put [] 0))
  else
  if n.val != 0 then signedRest x 0 e n.val else if c.val != 0 then signedRest x 1 e c.val else rest x 0 e 0 10
