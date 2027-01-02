-- editdist: Levenshtein distance with ONE Buf row: byte 0 = la, then a (la bytes), then b; 2 bytes LE.
-- lib: math
-- wanted: #14 fuel expression; #3 `<=`
-- case (hex): 00 -> 00 00
-- case (hex): 06 6b 69 74 74 65 6e 73 69 74 74 69 6e 67 -> 03 00
-- case (hex): 03 61 62 63 -> 03 00
-- case (hex): 00 61 62 63 -> 03 00
-- case (hex): 03 61 62 63 61 62 63 -> 00 00
-- case (hex): 08 69 6e 74 65 6e 74 69 6f 6e 65 78 65 63 75 74 69 6f 6e -> 06 00
-- case (hex): 05 -> 
-- case (hex): 28 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 41 43 47 54 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 54 47 43 41 41 43 -> 16 00
def iota : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, b => b
  | n + 1, j, e, b => if e < j then b else iota n (j + 1) e (bpush b j)
def inr : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, j, e, a, d, b => b
  | n + 1, x, c, j, e, a, d, b =>
    if e < j then b else
    let t := bget b j;
    inr n x c (j + 1) e a t (bset b j (umin (umin (t + 1) (bget b (j - 1) + 1)) (if rd x (a + j) == c then d else d + 1)))
def otr : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, a, e, b => b
  | n + 1, x, i, a, e, b => if a < i then b else otr n x (i + 1) a e (inr (len' x) x (rd x i) 1 e a (bget b 0) (bset b 0 i))
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else
  let r := bget (otr (len' x) x 1 a e (iota (len' x) 0 e bnew)) e;
  put (put [] r) (r >>> 8)
