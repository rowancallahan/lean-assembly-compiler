-- unexpand [-a] [-t TABLIST] < FILE: spaces and tabs at the start of a line (-a, -t: anywhere) become as many tabs as possible.
-- One single space inside a line stays. The stops are every multiple of one number (8), or a list; behind the last stop of
-- a list nothing is changed.
-- lib: Text Args Opts Num Print Tabs
-- stdin: yes
-- args: count
-- status: first
-- where the blanks from i on end that start in column c: also where no further stop follows
def blankEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, p, i, e, c => i
  | n + 1, x, t, p, i, e, c =>
    if i < e && (rd x i == 32 || rd x i == 9) then
      let s : UInt64 := stopAfter x t p c
      if s == 0 then i else blankEnd n x t p (i + 1) e (if rd x i == 9 then s else c + 1)
    else i
-- the column after the blanks i .. j - 1
def blankCol : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, p, i, j, c => c
  | n + 1, x, t, p, i, j, c => if i < j then blankCol n x t p (i + 1) j (if rd x i == 9 then stopAfter x t p c else c + 1) else c
-- tabs from column c to the last stop up to d, and spaces from there
def tabsTo : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, p, c, d, o => o
  | n + 1, x, t, p, c, d, o =>
    let s : UInt64 := stopAfter x t p c
    if s != 0 && s ≤ d then tabsTo n x t p s d (put o 9) else fill 65536 x (d - c) 32 o
-- the blanks i .. j - 1, from column c to column d; w is 2 at the start of a line
def blanks (x : List UInt8) (t p w i j c d : UInt64) (o : List UInt8) : List UInt8 :=
  let s : UInt64 := stopAfter x t p c
  if s == 0 || d < s || w != 2 && j == i + 1 && rd x i == 32 then copy (len' x) x i j o
  else tabsTo 1125899906842624 x t p c d o
-- a: 1 if blanks are changed anywhere, w: 0 if they are not changed here, 2 at the start of a line
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, p, a, i, e, c, w, o => o
  | n + 1, x, t, p, a, i, e, c, w, o =>
    if i < e then
      let b : UInt64 := rd x i
      if w != 0 && (b == 32 || b == 9) && stopAfter x t p c != 0 then
        let j : UInt64 := blankEnd (len' x) x t p i e c
        let d : UInt64 := blankCol (len' x) x t p i j c
        go n x t p a j e d a (blanks x t p w i j c d o)
      else go n x t p a (i + 1) e (if b == 10 then 0 else if b == 8 then (if c == 0 then 0 else c - 1) else c + 1) (if b == 10 then 2 else a) (put o b)
    else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := optOf x 0x61 0x74 116
  if g.ops != e then put [] 1 else
  let v : UInt64 := g.val
  let k : UInt64 := if v == 0 then 1 else stopCount (len' x) x v 0 0
  if k == 0 then put [] 1 else
  let t : UInt64 := if v == 0 then 8 else if k == 1 then itemValue (len' x) x (nextItem (len' x) x v) (itemEnd (len' x) x (nextItem (len' x) x v)) 0 else 0
  go (len' x) x t v (if v != 0 || (optOf x 0x61 0x74 97).val != 0 then 1 else 0) e (len x) 0 2 (put [] 0)
