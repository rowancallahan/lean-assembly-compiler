-- wc [-lwcm] < FILE: the numbers of lines, words and bytes. -m is -c (one byte is one character).
-- lib: Text Args Print Opts
-- stdin: yes
-- args: count
-- status: first
def newlines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then newlines n x (i + 1) e (if rd x i == 10 then a + 1 else a) else a
-- a word needs a visible character; w is 1 after the first one
def wordCount : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, w, a => a
  | n + 1, x, i, e, w, a =>
    if i < e then (if rd x i == 32 || 9 ≤ rd x i && rd x i ≤ 13 then wordCount n x (i + 1) e 0 a else if 32 < rd x i && rd x i < 127 then wordCount n x (i + 1) e 1 (a + 1 - w) else wordCount n x (i + 1) e w a) else a
-- one number, if it is wanted; f says if it is the first
def col (x : List UInt8) (want f w v : UInt64) (o : List UInt8) : List UInt8 :=
  if want == 0 then o else decPad x v w (if f == 1 then o else put o 32)
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x6d63776c 0 0
  if p.ops != e then put [] 1 else
  let l : UInt64 := if (optOf x 0x6d63776c 0 108).val == 0 then 0 else 1
  let w : UInt64 := if (optOf x 0x6d63776c 0 119).val == 0 then 0 else 1
  let c : UInt64 := if (optOf x 0x6d63776c 0 99).val == 0 then 0 else 1
  let k : UInt64 := if (optOf x 0x6d63776c 0 109).val == 0 then 0 else 1
  let q : UInt64 := l + w + c + k
  let a : UInt64 := if q == 0 then 1 else 0
  let z : UInt64 := if q == 1 then 1 else 7
  let o1 := col x (l + a) 1 z (newlines (len' x) x e (len x) 0) (put [] 0)
  let o2 := col x (w + a) (if l + a == 0 then 1 else 0) z (wordCount (len' x) x e (len x) 0 0) o1
  let o3 := col x k (if l + w == 0 then 1 else 0) z (len x - e) o2
  put (col x (c + a) (if l + w + k + a == 0 then 1 else 0) z (len x - e) o3) 10
