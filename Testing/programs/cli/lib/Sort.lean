-- sorting: the numbers in a buffer are where lines start in the text, which ends at e
-- o says how lines are compared: 1 -d, 2 -f, 4 -i, 8 -n, 16 -b, 32 -r
def blankByte (c : UInt64) : UInt64 := if c == 32 || c == 9 then 1 else 0
-- 1 if -d or -i leaves the byte c out
def ignored (o c : UInt64) : UInt64 :=
  if o &&& 1 != 0 && !(c == 32 || c == 9 || 48 ≤ c && c ≤ 57 || 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122) then 1
  else if o &&& 4 != 0 && !(32 ≤ c && c ≤ 126) then 1 else 0
def folded (o c : UInt64) : UInt64 := if o &&& 2 != 0 && 97 ≤ c && c ≤ 122 then c - 32 else c
-- past the bytes that are left out
def pastIgnored : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, o => i
  | n + 1, x, i, e, o => if i < e && ignored o (rd x i) == 1 then pastIgnored n x (i + 1) e o else i
def pastBlanks : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blankByte (rd x i) == 1 then pastBlanks n x (i + 1) e else i
-- the texts i .. e - 1 and j .. d - 1 without the left out bytes, capitals for small letters with -f: 0 before, 1 equal, 2 after
def textOrder : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d, o => 1
  | n + 1, x, i, e, j, d, o =>
    let a : UInt64 := pastIgnored (len' x) x i e o
    let b : UInt64 := pastIgnored (len' x) x j d o
    if a < e && b < d then
      (if folded o (rd x a) < folded o (rd x b) then 0 else if folded o (rd x b) < folded o (rd x a) then 2 else textOrder n x (a + 1) e (b + 1) d o)
    else if a < e then 2 else if b < d then 0 else 1
def digitsEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && 48 ≤ rd x i && rd x i ≤ 57 then digitsEnd n x (i + 1) e else i
def zerosEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && rd x i == 48 then zerosEnd n x (i + 1) e else i
-- the end of i .. g - 1 without its last zeros
def trimmed : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, g => g
  | n + 1, x, i, g => if i < g && rd x (g - 1) == 48 then trimmed n x i (g - 1) else g
-- the number a line starts with. s: 0 below zero, 1 zero, 2 above; i .. a - 1 the digits before the point without leading
-- zeros; f .. g - 1 those behind it without trailing zeros
structure Numb where
  s : UInt64
  i : UInt64
  a : UInt64
  f : UInt64
  g : UInt64
def numberAt (x : List UInt8) (i e : UInt64) : Numb :=
  let p : UInt64 := pastBlanks (len' x) x i e
  let m : UInt64 := if p < e && rd x p == 45 then 1 else 0
  let q : UInt64 := zerosEnd (len' x) x (p + m) e
  let a : UInt64 := digitsEnd (len' x) x q e
  let f : UInt64 := if a < e && rd x a == 46 then a + 1 else a
  let g : UInt64 := trimmed (len' x) x f (digitsEnd (len' x) x f e)
  { s := if a == q && g == f then 1 else if m == 1 then 0 else 2, i := q, a := a, f := f, g := g }
-- the order of the digits of two numbers: a longer whole part is more
def sizeOrder (x : List UInt8) (i a f g j b h k : UInt64) : UInt64 :=
  if a - i < b - j then 0 else if b - j < a - i then 2 else
  let c : UInt64 := order (len' x) x i a j b
  if c == 1 then order (len' x) x f g h k else c
def numberOrder (x : List UInt8) (i e j d : UInt64) : UInt64 :=
  let p := numberAt x i e
  let q := numberAt x j d
  if p.s < q.s then 0 else if q.s < p.s then 2 else if p.s == 1 then 1
  else if p.s == 2 then sizeOrder x p.i p.a p.f p.g q.i q.a q.f q.g
  else sizeOrder x q.i q.a q.f q.g p.i p.a p.f p.g
-- the two lines by the options o, without looking at the other bytes
def keyOrder (x : List UInt8) (o i e j d : UInt64) : UInt64 :=
  if o &&& 8 != 0 then numberOrder x i e j d else
  let a : UInt64 := if o &&& 16 != 0 then pastBlanks (len' x) x i e else i
  let b : UInt64 := if o &&& 16 != 0 then pastBlanks (len' x) x j d else j
  textOrder (len' x) x a e b d o
-- 1 if the line at i may stand before the line at j; lines equal by the options are put in the order of their bytes
def lineLe (x : List UInt8) (o e i j : UInt64) : UInt64 :=
  let p : UInt64 := lineEnd (len' x) x i e
  let q : UInt64 := lineEnd (len' x) x j e
  let k : UInt64 := keyOrder x o i p j q
  let c : UInt64 := if k == 1 then order (len' x) x i p j q else k
  if o &&& 32 != 0 then (if c == 0 then 0 else 1) else if c == 2 then 0 else 1
-- append the two sorted pieces p .. pe - 1 and q .. qe - 1 of the buffer as one
def merge : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, o, e, p, pe, q, qe, b => b
  | n + 1, x, o, e, p, pe, q, qe, b =>
    if p < pe && (!(q < qe) || lineLe x o e (bget b p) (bget b q) == 1) then merge n x o e (p + 1) pe q qe (bpush b (bget b p))
    else if q < qe then merge n x o e p pe (q + 1) qe (bpush b (bget b q))
    else b
-- append the numbers i .. i + k - 1 of the buffer, sorted
def sorted : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, o, e, i, k, b => b
  | n + 1, x, o, e, i, k, b =>
    if k < 2 then (if k == 0 then b else bpush b (bget b i)) else
    let h : UInt64 := k / 2
    let b1 := sorted n x o e i h b
    let p : UInt64 := bsize b1 - h
    let b2 := sorted n x o e (i + h) (k - h) b1
    let q : UInt64 := bsize b2 - (k - h)
    merge (len' x) x o e p (p + h) q (bsize b2) b2
-- append where the lines of i .. e - 1 start
def starts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, b => b
  | n + 1, x, i, e, b => if i < e then starts n x (nextLine (lineEnd (len' x) x i e) e) e (bpush b i) else b
