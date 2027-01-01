-- sort [-rubdfinm] [-c | -C] < FILE: the lines in order. -r: the other way round, -u: of lines that compare equal only one;
-- -b -d -f -i -n say how they compare; lines equal by these are ordered by their bytes. -c: only say whether they are in
-- order (-C: silently). -m: the input is already sorted (sorting it gives the same).
-- The output is what goes to stdout, a 0 byte, what goes to stderr, and the status.
-- lib: Text Args Opts AllOpts Order Same Sort Print
-- stdin: yes
-- args: count
-- status: both
-- print the lines k .. of the buffer; with u = 1 not those that compare equal to the one before (p; 0: none)
def print : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, t, u, e, p, k, b, o => o
  | n + 1, x, t, u, e, p, k, b, o =>
    if k < bsize b then
      let i : UInt64 := bget b k
      let j : UInt64 := lineEnd (len' x) x i e
      if u == 1 && p != 0 && keyOrder x t p (lineEnd (len' x) x p e) i j == 1 then print n x t u e i (k + 1) b o
      else print n x t u e i (k + 1) b (put (copy (len' x) x i j o) 10)
    else o
-- the number of the first line (from k = 1) that may not follow the one before it, 0 if none; i: the line k + 1
def disorder : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, t, u, e, k, s, b => 0
  | n + 1, x, t, u, e, k, s, b =>
    if k < s then
      let p : UInt64 := bget b (k - 1)
      let i : UInt64 := bget b k
      if lineLe x t e p i == 0 || u == 1 && keyOrder x t p (lineEnd (len' x) x p e) i (lineEnd (len' x) x i e) == 1 then k + 1
      else disorder n x t u e (k + 1) s b
    else 0
-- "sort: disorder at line "
def complaint (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let o1 := put (put (put (put (put (put (put (put (put (put (put (put o 115) 111) 114) 116) 58) 32) 100) 105) 115) 111) 114) 100
  put (put (put (put (put (put (put (put (put (put (put o1 101) 114) 32) 97) 116) 32) 108) 105) 110) 101) 32
def flag (x : List UInt8) (c : UInt64) (g : Buf) : UInt64 := flagIn (len' x) c 0 g
-- -c and -C: nothing on stdout; with -c a line on stderr when the lines are not in order
def check (x : List UInt8) (t u q k : UInt64) (l : Buf) : List UInt8 :=
  let w : UInt64 := if k == 0 then 0 else disorder (len' x) x t u (len x) 1 k l
  if w == 0 then put (put [] 0) 0
  else if q == 1 then put (put [] 0) 1
  else put (put (dec 20 x w (complaint x (put [] 0))) 10) 1
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let a := getAll (len' x) x 1 s 0x24625c00000008 0 0 bnew
  if a.ops != s then put (put [] 0) 2 else
  let g := a.b
  let t : UInt64 := flag x 100 g + 2 * flag x 102 g + 4 * flag x 105 g + 8 * flag x 110 g + 16 * flag x 98 g + 32 * flag x 114 g
  let u : UInt64 := flag x 117 g
  let c : UInt64 := flag x 99 g
  let q : UInt64 := flag x 67 g
  let l := starts (len' x) x s (len x) bnew
  let k : UInt64 := bsize l
  if c == 1 || q == 1 then check x t u q k l else
  let b := sorted 64 x t (len x) 0 k l
  put (put (print (len' x) x t u (len x) 0 (bsize b - k) b []) 0) 0
