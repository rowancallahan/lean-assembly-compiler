-- a pattern as numbers in a buffer; every node stands behind its parts, and its last number says what it is:
--   0 0 0 byte 0 | w0 w1 w2 w3 1: a set of bytes, one bit each | nul fin len 2: one after the other, len is the length of the second | 0 0 len 3: one or the other
--   | 0 fin 4: any number of times | 0 0 0 mask 5: a place, one bit for each kind (`here`) | 6: the empty text | 7: nothing
-- A place with the mask 256 n + 48 is everywhere (32 or 16 of `here` always holds): the mark n in front of a group, for lib/Groups
-- `nul` and `fin` change while a line is read. A mark stands for the place where a match began, 0 for none; the largest one counts.
structure Run where
  b : Buf
  nul : UInt64
  fin : UInt64
  live : UInt64
def larger (p q : UInt64) : UInt64 := if p < q then q else p
-- 1 if the byte c (256: none) is in the node that ends before e
def bitOf (c a : UInt64) : UInt64 := (a >>> (c &&& 63)) &&& 1
def fitsByte (t e c : UInt64) (b : Buf) : UInt64 :=
  if t == 0 then (if bget b (e - 2) == c then 1 else 0) else
  if c < 256 then bitOf c (bget b (e - 5 + c / 64)) else 0
-- one byte c for the pattern that ends before e. k: the mark that comes in before c. After c: nul is 1 if the pattern fits the empty text here (w says where), fin is the mark that comes out, live is the largest mark that is still inside or comes out
def pass : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Run
  | 0, e, k, c, w, b => { b := b, nul := 0, fin := 0, live := 0 }
  | n + 1, e, k, c, w, b =>
    let t : UInt64 := bget b (e - 1)
    if t < 2 then
      let g : UInt64 := if fitsByte t e c b == 1 then k else 0
      { b := b, nul := 0, fin := g, live := g } else
    if t == 2 then
      let q : UInt64 := e - 4
      let p : UInt64 := q - bget b (e - 2)
      let g : UInt64 := larger (bget b (e - 3)) (if bget b (e - 4) == 1 then k else 0)
      let r := pass n p k c w b
      let rn := r.nul
      let rf := r.fin
      let rv := r.live
      let s := pass n q g c w r.b
      let sn := s.nul
      let sf := s.fin
      let v := larger rv s.live
      { b := bset (bset s.b (e - 4) rn) (e - 3) rf, nul := if sn == 1 then rn else 0, fin := larger sf (if sn == 1 then rf else 0), live := v } else
    if t == 3 then
      let q : UInt64 := e - 4
      let p : UInt64 := q - bget b (e - 2)
      let r := pass n p k c w b
      let rn := r.nul
      let rf := r.fin
      let rv := r.live
      let s := pass n q k c w r.b
      { b := s.b, nul := if rn == 1 then 1 else s.nul, fin := larger rf s.fin, live := larger rv s.live } else
    if t == 4 then
      let g : UInt64 := larger (bget b (e - 2)) k
      let r := pass n (e - 3) g c w b
      let rf := r.fin
      let rv := r.live
      { b := bset r.b (e - 2) rf, nul := 1, fin := rf, live := rv } else
    if t == 5 then { b := b, nul := if w &&& bget b (e - 2) == 0 then 0 else 1, fin := 0, live := 0 } else
    { b := b, nul := if t == 6 then 1 else 0, fin := 0, live := 0 }
-- 1 for a letter, a digit and `_`
def wordByte (c : UInt64) : UInt64 := if 97 ≤ c && c ≤ 122 || 65 ≤ c && c ≤ 90 || 48 ≤ c && c ≤ 57 || c == 95 then 1 else 0
-- what the place j is in the text i .. e - 1: 1 the start, 2 the end, 4 the start of a word, 8 the end of one, 16 one of the two, 32 none of the two, 64 no word before it, 128 none after it
def here (x : List UInt8) (i j e : UInt64) : UInt64 :=
  let p : UInt64 := if i < j then wordByte (rd x (j - 1)) else 0
  let q : UInt64 := if j < e then wordByte (rd x j) else 0
  (if i == j then 1 else 0) + (if j == e then 2 else 0) + (if p == q then 32 else if p == 0 then 20 else 24) + (if p == 0 then 64 else 0) + (if q == 0 then 128 else 0)
structure Hit where
  b : Buf
  ok : UInt64
def scan : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Hit
  | 0, x, z, i, j, e, u, f, b => { b := b, ok := 0 }
  | n + 1, x, z, i, j, e, u, f, b =>
    if u == 1 || f != 0 then { b := b, ok := 1 } else
    if j < e then
      let r := pass 65536 z 1 (rd x j) (here x i (j + 1) e) b
      let rn := r.nul
      let rf := r.fin
      scan n x z i (j + 1) e rn rf r.b
    else { b := b, ok := 0 }
-- ok is 1 if the pattern that ends before z fits a piece of the text i .. e - 1
def search (x : List UInt8) (z i e : UInt64) (b : Buf) : Hit :=
  let r := pass 65536 z 0 256 (here x i i e) b
  let rn := r.nul
  let rf := r.fin
  scan (len' x) x z i i e rn rf r.b
