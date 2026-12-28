-- sorting: the numbers in a buffer are where lines start in the text, which ends at e
-- 1 if the line at i may stand before the line at j; r is 1 for the reversed order
def lineLe (x : List UInt8) (r e i j : UInt64) : UInt64 :=
  let c : UInt64 := order (len' x) x i (lineEnd (len' x) x i e) j (lineEnd (len' x) x j e)
  if r == 1 then (if c == 0 then 0 else 1) else if c == 2 then 0 else 1
-- append the two sorted pieces p .. pe - 1 and q .. qe - 1 of the buffer as one
def merge : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, r, e, p, pe, q, qe, b => b
  | n + 1, x, r, e, p, pe, q, qe, b =>
    if p < pe && (!(q < qe) || lineLe x r e (bget b p) (bget b q) == 1) then merge n x r e (p + 1) pe q qe (bpush b (bget b p))
    else if q < qe then merge n x r e p pe (q + 1) qe (bpush b (bget b q))
    else b
-- append the numbers i .. i + k - 1 of the buffer, sorted
def sorted : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, r, e, i, k, b => b
  | n + 1, x, r, e, i, k, b =>
    if k < 2 then (if k == 0 then b else bpush b (bget b i)) else
    let h : UInt64 := k / 2
    let b1 := sorted n x r e i h b
    let p : UInt64 := bsize b1 - h
    let b2 := sorted n x r e (i + h) (k - h) b1
    let q : UInt64 := bsize b2 - (k - h)
    merge (len' x) x r e p (p + h) q (bsize b2) b2
-- append where the lines of i .. e - 1 start
def starts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, b => b
  | n + 1, x, i, e, b => if i < e then starts n x (nextLine (lineEnd (len' x) x i e) e) e (bpush b i) else b
