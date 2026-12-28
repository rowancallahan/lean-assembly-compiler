-- unexpand [-a] [-t N] < FILE: spaces and tabs at the start of a line (-a, -t: anywhere) become as many tabs as possible. One single space inside a line stays.
-- lib: Text Args Opts Num Print
-- stdin: yes
-- args: count
-- status: first
-- where the blanks from i on end, and in which column, if they start in column c
def blankEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && (rd x i == 32 || rd x i == 9) then blankEnd n x (i + 1) e else i
def blankCol : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, i, j, c => c
  | n + 1, x, t, i, j, c => if i < j then blankCol n x t (i + 1) j (if rd x i == 9 then c + (t - c % t) else c + 1) else c
-- the blanks i .. j - 1, from column c to column d; w is 2 at the start of a line
def blanks (x : List UInt8) (t w i j c d : UInt64) (o : List UInt8) : List UInt8 :=
  if c / t == d / t || w != 2 && j == i + 1 && rd x i == 32 then copy (len' x) x i j o
  else fill 4096 x (d % t) 32 (fill (len' x) x (d / t - c / t) 9 o)
-- a: 1 if blanks are changed anywhere, w: 0 if they are not changed here, 2 at the start of a line
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, a, i, e, c, w, o => o
  | n + 1, x, t, a, i, e, c, w, o =>
    if i < e then
      let b : UInt64 := rd x i
      if w != 0 && (b == 32 || b == 9) then
        let j : UInt64 := blankEnd (len' x) x i e
        let d : UInt64 := blankCol (len' x) x t i j c
        go n x t a j e d a (blanks x t w i j c d o)
      else go n x t a (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (if b == 10 then 2 else a) (put o b)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p := optOf x 0x61 0x74 116
  let t : UInt64 := if p.val == 0 then 8 else num x p.val
  if p.ops != e || t == 0 || 4096 < t then put [] 1 else
  go (len' x) x t (if p.val != 0 || (optOf x 0x61 0x74 97).val != 0 then 1 else 0) e (len x) 0 2 (put [] 0)
