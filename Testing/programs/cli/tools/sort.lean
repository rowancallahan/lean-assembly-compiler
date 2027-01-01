-- sort [-rubdfinm] [-t CHAR] [-k KEYDEF ..] [-c | -C] < FILE: the lines in order. -r: the other way round, -u: of lines that compare equal only one;
-- -b -d -f -i -n say how they compare, -k which part of a line (with -t the byte between fields); lines equal by these are
-- ordered by their bytes. -c: only say whether they are in
-- order (-C: silently). -m: the input is already sorted (sorting it gives the same).
-- The output is what goes to stdout, a 0 byte, what goes to stderr, and the status.
-- lib: Text Args Opts AllOpts Num Skip Order Same Sort Print
-- stdin: yes
-- args: count
-- status: both
-- print the lines k .. of the buffer; with u = 1 not those that compare equal to the one before (p; 0: none)
def print : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → List UInt8 → List UInt8
  | 0, x, o0, t, u, e, p, k, g, b, o => o
  | n + 1, x, o0, t, u, e, p, k, g, b, o =>
    if k < bsize b then
      let i : UInt64 := bget b k
      let j : UInt64 := lineEnd (len' x) x i e
      if u == 1 && p != 0 && compared x o0 t p (lineEnd (len' x) x p e) i j g == 1 then print n x o0 t u e i (k + 1) g b o
      else print n x o0 t u e i (k + 1) g b (put (copy (len' x) x i j o) 10)
    else o
-- the number of the first line (from k = 1) that may not follow the one before it, 0 if none
def disorder : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64
  | 0, x, o, t, u, e, k, s, g, b => 0
  | n + 1, x, o, t, u, e, k, s, g, b =>
    if k < s then
      let p : UInt64 := bget b (k - 1)
      let i : UInt64 := bget b k
      if lineLe x o t e p i g == 0 || u == 1 && compared x o t p (lineEnd (len' x) x p e) i (lineEnd (len' x) x i e) g == 1 then k + 1
      else disorder n x o t u e (k + 1) s g b
    else 0
def complaint (x : List UInt8) (o : List UInt8) : List UInt8 := puts o "sort: disorder at line "
def flag (x : List UInt8) (c : UInt64) (g : Buf) : UInt64 := flagIn (len' x) c 0 g
-- 1 if every -k is a keydef and every -t one byte
def allGood : Nat → List UInt8 → UInt64 → Buf → UInt64
  | 0, x, w, g => 1
  | n + 1, x, w, g =>
    if w < bsize g then
      (if bget g w == 107 && (keyAt x (bget g (w + 1))).ok == 0 then 0
       else if bget g w == 116 && (rd x (bget g (w + 1)) == 0 || rd x (bget g (w + 1) + 1) != 0) then 0
       else allGood n x (w + 2) g)
    else 1
-- the byte of the last -t, 256 without one
def separator : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, w, t, g => t
  | n + 1, x, w, t, g =>
    if w < bsize g then separator n x (w + 2) (if bget g w == 116 then rd x (bget g (w + 1)) else t) g else t
-- -c and -C: nothing on stdout; with -c a line on stderr when the lines are not in order
def check (x : List UInt8) (o t u q k : UInt64) (g l : Buf) : List UInt8 :=
  let w : UInt64 := if k == 0 then 0 else disorder (len' x) x o t u (len x) 1 k g l
  if w == 0 then put (put [] 0) 0
  else if q == 1 then put (put [] 0) 1
  else put (put (dec 20 x w (complaint x (put [] 0))) 10) 1
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let a := getAll (len' x) x 1 s 0x24625c00000008 0x10080000000000 0 bnew
  if a.ops != s then put (put [] 0) 2 else
  let g := a.b
  if allGood (len' x) x 0 g == 0 then put (put [] 0) 2 else
  let o : UInt64 := flag x 100 g + 2 * flag x 102 g + 4 * flag x 105 g + 8 * flag x 110 g + 16 * flag x 98 g + 32 * flag x 114 g
  let t : UInt64 := separator (len' x) x 0 256 g
  let u : UInt64 := flag x 117 g
  let c : UInt64 := flag x 99 g
  let q : UInt64 := flag x 67 g
  let l := starts (len' x) x s (len x) bnew
  let k : UInt64 := bsize l
  if c == 1 || q == 1 then check x o t u q k g l else
  let b := sorted 64 x o t (len x) 0 k g l
  put (put (print (len' x) x o t u (len x) 0 (bsize b - k) g b []) 0) 0
