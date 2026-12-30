-- all options in one pass, for tools with more than 8 letters. A set of letters is a number with the bit c - 64 for the letter c
def inMask (s c : UInt64) : UInt64 := if 64 ≤ c && c < 128 then (s >>> (c - 64)) &&& 1 else 0
-- b: for every option its letter and where its value is; ops: where the operands start, 0 if an option is wrong
structure Given where
  b : Buf
  ops : UInt64
-- the options in the bytes i .. e - 1, as getopt reads them: letters f without a value, letters w with one; s is 1 inside an argument
def getAll : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Given
  | 0, x, i, e, f, w, s, b => { b := b, ops := 0 }
  | n + 1, x, i, e, f, w, s, b =>
    if s == 0 then
      (if i < e && rd x i == 45 && rd x (i + 1) != 0 then
        (if rd x (i + 1) == 45 && rd x (i + 2) == 0 then { b := b, ops := i + 3 } else getAll n x (i + 1) e f w 1 b)
      else { b := b, ops := i })
    else if rd x i == 0 then getAll n x (i + 1) e f w 0 b
    else if inMask f (rd x i) == 1 then getAll n x (i + 1) e f w 1 (bpush (bpush b (rd x i)) i)
    else if inMask w (rd x i) == 1 then
      let p : UInt64 := if rd x (i + 1) == 0 then i + 2 else i + 1
      if p < e then getAll n x (argEnd (len' x) x p + 1) e f w 0 (bpush (bpush b (rd x i)) p) else { b := b, ops := 0 }
    else { b := b, ops := 0 }
-- 1 if the letter c is among the options from k on
def flagIn : Nat → UInt64 → UInt64 → Buf → UInt64
  | 0, c, k, b => 0
  | n + 1, c, k, b => if k < bsize b then (if bget b k == c then 1 else flagIn n c (k + 2) b) else 0
