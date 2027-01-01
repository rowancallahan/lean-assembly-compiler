-- sorting: the numbers in a buffer are where lines start in the text, which ends at e
-- o says how lines are compared: 1 -d, 2 -f, 4 -i, 8 -n, 16 -b, 32 -r. g lists the options: a letter and the place of its
-- value; a `-k` (107) gives a key, `-t` (116) the byte between two fields (t; 256 if there is none)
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
-- where the non-blanks from i on end
def wordEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blankByte (rd x i) == 0 then wordEnd n x (i + 1) e else i
def byteAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, i, e => i
  | n + 1, x, t, i, e => if i < e && rd x i != t then byteAt n x t (i + 1) e else i
-- past k fields of the line that ends at e: with -t up to the k-th t and past it, else k times blanks and non-blanks
def pastField (x : List UInt8) (t i e : UInt64) : UInt64 :=
  if t == 256 then wordEnd (len' x) x (pastBlanks (len' x) x i e) e else byteAt (len' x) x t i e
def pastFields : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, t, i, e, k => i
  | n + 1, x, t, i, e, k =>
    if k == 0 || !(i < e) then i else
    let j : UInt64 := pastField x t i e
    pastFields n x t (if t == 256 || !(j < e) then j else j + 1) e (k - 1)
-- a keydef: f1.c1 and f2.c2 (f2 = 0: none; c2 = 0: the end of the field), the letters behind each; ok = 0: not one
structure Key where
  ok : UInt64
  f1 : UInt64
  c1 : UInt64
  f2 : UInt64
  c2 : UInt64
  m1 : UInt64
  m2 : UInt64
-- where the digits from i on end, and their number (2 ^ 40 for all above)
def numberFrom : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, v => v
  | n + 1, x, i, v =>
    if 48 ≤ rd x i && rd x i ≤ 57 then numberFrom n x (i + 1) (if 1099511627776 < v * 10 + (rd x i - 48) then 1099511627776 else v * 10 + (rd x i - 48)) else v
def numberEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if 48 ≤ rd x i && rd x i ≤ 57 then numberEnd n x (i + 1) else i
def letterBit (c : UInt64) : UInt64 :=
  if c == 100 then 1 else if c == 102 then 2 else if c == 105 then 4 else if c == 110 then 8 else if c == 98 then 16 else if c == 114 then 32 else 0
def letters : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, m => m
  | n + 1, x, i, m => if letterBit (rd x i) != 0 then letters n x (i + 1) (m ||| letterBit (rd x i)) else m
def lettersEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if letterBit (rd x i) != 0 then lettersEnd n x (i + 1) else i
def keyAt (x : List UInt8) (p : UInt64) : Key :=
  let a : UInt64 := numberEnd (len' x) x p
  let f1 : UInt64 := numberFrom (len' x) x p 0
  let dot : UInt64 := if rd x a == 46 then 1 else 0
  let b : UInt64 := if dot == 1 then numberEnd (len' x) x (a + 1) else a
  let c1 : UInt64 := if dot == 1 then numberFrom (len' x) x (a + 1) 0 else 1
  let m1 : UInt64 := letters (len' x) x b 0
  let q : UInt64 := lettersEnd (len' x) x b
  let two : UInt64 := if rd x q == 44 then 1 else 0
  let c : UInt64 := if two == 1 then numberEnd (len' x) x (q + 1) else q
  let f2 : UInt64 := if two == 1 then numberFrom (len' x) x (q + 1) 0 else 0
  let dot2 : UInt64 := if two == 1 && rd x c == 46 then 1 else 0
  let d : UInt64 := if dot2 == 1 then numberEnd (len' x) x (c + 1) else c
  let c2 : UInt64 := if dot2 == 1 then numberFrom (len' x) x (c + 1) 0 else 0
  let m2 : UInt64 := if two == 1 then letters (len' x) x d 0 else 0
  let z : UInt64 := if two == 1 then lettersEnd (len' x) x d else d
  let good : UInt64 := if a != p && f1 != 0 && (dot == 0 || b != a + 1 && c1 != 0) && (two == 0 || c != q + 1 && f2 != 0) && (dot2 == 0 || d != c + 1) && rd x z == 0 then 1 else 0
  { ok := good, f1 := f1, c1 := c1, f2 := f2, c2 := c2, m1 := m1, m2 := m2 }
-- where the key starts in the line i .. e - 1
def keyStart (x : List UInt8) (t i e f c skip : UInt64) : UInt64 :=
  let a : UInt64 := pastFields (len' x) x t i e (f - 1)
  let b : UInt64 := if skip != 0 then pastBlanks (len' x) x a e else a
  skipBytes b e (c - 1)
-- where it ends
def keyStop (x : List UInt8) (t i e f c skip : UInt64) : UInt64 :=
  if f == 0 then e else
  let a : UInt64 := pastFields (len' x) x t i e (f - 1)
  if c == 0 then pastField x t a e else
  let b : UInt64 := if skip != 0 then pastBlanks (len' x) x a e else a
  skipBytes b e c
def turned (o c : UInt64) : UInt64 := if o &&& 32 != 0 then 2 - c else c
-- the two lines by one key; its own letters, if it has some, else the options o
def oneKey (x : List UInt8) (o t p i e j d : UInt64) : UInt64 :=
  let k := keyAt x p
  let own : UInt64 := k.m1 ||| k.m2
  let q : UInt64 := if own == 0 then o else own
  let s1 : UInt64 := if own == 0 then o &&& 16 else k.m1 &&& 16
  let s2 : UInt64 := if own == 0 then o &&& 16 else k.m2 &&& 16
  let a : UInt64 := keyStart x t i e k.f1 k.c1 s1
  let b : UInt64 := keyStop x t i e k.f2 k.c2 s2
  let c : UInt64 := keyStart x t j d k.f1 k.c1 s1
  let h : UInt64 := keyStop x t j d k.f2 k.c2 s2
  turned q (keyOrder x (q &&& 47) a (if b < a then a else b) c (if h < c then c else h))
-- the keys from the pair w of g on, one after the other; 1: equal by all
def keysOrder : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, o, t, i, e, j, d, w, g => 1
  | n + 1, x, o, t, i, e, j, d, w, g =>
    if w < bsize g then
      (if bget g w == 107 then
         (let c : UInt64 := oneKey x o t (bget g (w + 1)) i e j d
          if c == 1 then keysOrder n x o t i e j d (w + 2) g else c)
       else keysOrder n x o t i e j d (w + 2) g)
    else 1
-- the two lines by the keys, or by the whole line if there is no -k
def compared (x : List UInt8) (o t i e j d : UInt64) (g : Buf) : UInt64 :=
  if flagIn (len' x) 107 0 g == 0 then turned o (keyOrder x o i e j d) else keysOrder (len' x) x o t i e j d 0 g
-- 1 if the line at i may stand before the line at j; lines equal by the keys are put in the order of their bytes
def lineLe (x : List UInt8) (o t e i j : UInt64) (g : Buf) : UInt64 :=
  let p : UInt64 := lineEnd (len' x) x i e
  let q : UInt64 := lineEnd (len' x) x j e
  let k : UInt64 := compared x o t i p j q g
  let c : UInt64 := if k == 1 then turned o (order (len' x) x i p j q) else k
  if c == 2 then 0 else 1
-- append the two sorted pieces p .. pe - 1 and q .. qe - 1 of the buffer as one
def merge : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, x, o, t, e, p, pe, q, qe, g, b => b
  | n + 1, x, o, t, e, p, pe, q, qe, g, b =>
    if p < pe && (!(q < qe) || lineLe x o t e (bget b p) (bget b q) g == 1) then merge n x o t e (p + 1) pe q qe g (bpush b (bget b p))
    else if q < qe then merge n x o t e p pe (q + 1) qe g (bpush b (bget b q))
    else b
-- append the numbers i .. i + k - 1 of the buffer, sorted
def sorted : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, x, o, t, e, i, k, g, b => b
  | n + 1, x, o, t, e, i, k, g, b =>
    if k < 2 then (if k == 0 then b else bpush b (bget b i)) else
    let h : UInt64 := k / 2
    let b1 := sorted n x o t e i h g b
    let p : UInt64 := bsize b1 - h
    let b2 := sorted n x o t e (i + h) (k - h) g b1
    let q : UInt64 := bsize b2 - (k - h)
    merge (len' x) x o t e p (p + h) q (bsize b2) g b2
-- append where the lines of i .. e - 1 start
def starts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, b => b
  | n + 1, x, i, e, b => if i < e then starts n x (nextLine (lineEnd (len' x) x i e) e) e (bpush b i) else b
