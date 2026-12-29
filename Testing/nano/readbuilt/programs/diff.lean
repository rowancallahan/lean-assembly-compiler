-- diff: two short files with a 0 between them, every line with its newline; at most 255 lines each.  ` ` a line of both, `-` of the first, `+` of the second.
-- The table of the longest common subsequences is a `List UInt8` that is read while it grows.
def eol : Nat → List UInt8 → UInt64 → UInt64
  | 0, _, i => i
  | n + 1, x, i => if i < len x then (if rd x i == 10 then i else eol n x (i + 1)) else i
def zero : Nat → List UInt8 → UInt64 → UInt64
  | 0, _, i => i
  | n + 1, x, i => if i < len x then (if rd x i == 0 then i else zero n x (i + 1)) else i
-- where the lines of i .. e - 1 begin
def lines : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, _, _, _, b => b
  | n + 1, x, i, e, b => if i < e then lines n x (eol (len' x) x i + 1) e (bpush b i) else b
def same : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => 0
  | n + 1, x, i, j => if rd x i == rd x j then (if rd x i == 10 then 1 else same n x (i + 1) (j + 1)) else 0
-- cell k: row k / w from the last line of the first file, column k % w from the last of the second
def tab : Nat → List UInt8 → UInt64 → Buf → Buf → List UInt8 → List UInt8
  | 0, _, _, _, _, t => t
  | n + 1, x, w, a, b, t =>
    let k := len t;
    let r := k / w;
    let c := k % w;
    if bsize a < r then t else
    if r == 0 || c == 0 then tab n x w a b (put t 0) else
    if same (len' x) x (bget a (bsize a - r)) (bget b (bsize b - c)) == 1 then tab n x w a b (put t (rd t (k - w - 1) + 1)) else
    tab n x w a b (put t (if rd t (k - w) < rd t (k - 1) then rd t (k - 1) else rd t (k - w)))
def line : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, o => o
  | n + 1, x, i, o => if rd x i == 10 then put o 10 else line n x (i + 1) (put o (rd x i))
-- r and c: lines left of the first and the second file; t is only read
def walk : Nat → List UInt8 → UInt64 → Buf → Buf → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, _, _, _, _, _, o => o
  | n + 1, x, w, a, b, t, r, c, o =>
    let i := bget a (bsize a - r);
    let j := bget b (bsize b - c);
    if r == 0 then (if c == 0 then o else walk n x w a b t r (c - 1) (line (len' x) x j (put o 43))) else
    if c == 0 then walk n x w a b t (r - 1) c (line (len' x) x i (put o 45)) else
    if same (len' x) x i j == 1 then walk n x w a b t (r - 1) (c - 1) (line (len' x) x i (put o 32)) else
    if rd t ((r - 1) * w + c) < rd t (r * w + c - 1) then walk n x w a b t r (c - 1) (line (len' x) x j (put o 43)) else
    walk n x w a b t (r - 1) c (line (len' x) x i (put o 45))
def m (x : List UInt8) : List UInt8 :=
  let z := zero (len' x) x 0;
  let a := lines (len' x) x 0 z bnew;
  let b := lines (len' x) x (z + 1) (len x) bnew;
  if 255 < bsize a || 255 < bsize b then put [] 63 else
  let w := bsize b + 1;
  let t := tab 65536 x w a b [];
  walk 512 x w a b t (bsize a) (bsize b) []
