-- reading the text of a pattern into the numbers of lib/Pat
structure Cur where
  b : Buf
  i : UInt64
-- the set of bytes under work is the last four numbers of the buffer
def withBit (c a : UInt64) : UInt64 := let u : UInt64 := 1; a ||| (u <<< (c &&& 63))
def addByte (c : UInt64) (b : Buf) : Buf := let k : UInt64 := bsize b - 4 + c / 64; bset b k (withBit c (bget b k))
def otherCase (c : UInt64) : UInt64 := if 65 ≤ c && c ≤ 90 then c + 32 else if 97 ≤ c && c ≤ 122 then c - 32 else c
-- f is 1 if small and capital letters are the same
def addOne (f c : UInt64) (b : Buf) : Buf := if f == 1 then addByte (otherCase c) (addByte c b) else addByte c b
def addRange : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, f, c, d, b => b
  | n + 1, f, c, d, b => if c ≤ d then addRange n f (c + 1) d (addOne f c b) else b
def addClass : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, f, k, c, b => b
  | n + 1, f, k, c, b => if inClass k c == 1 then addClass n f k (c + 1) (addOne f c b) else addClass n f k (c + 1) b
def turn : Nat → UInt64 → Buf → Buf
  | 0, k, b => b
  | n + 1, k, b => turn n (k + 1) (bset b k (bget b k ^^^ 0xffffffffffffffff))
-- the set is done; g is 1 for all other bytes
def endSet (g : UInt64) (b : Buf) : Buf := let k : UInt64 := bsize b - 4; if g == 1 then bpush (turn 4 k b) 1 else bpush b 1
def newSet (b : Buf) : Buf := bpush (bpush (bpush (bpush b 0) 0) 0) 0
-- what a letter behind a backslash stands for in sed and awk, 0 if nothing: \a \f \n \r \t \v
def letter (c : UInt64) : UInt64 := if c == 110 then 10 else if c == 116 then 9 else if c == 114 then 13 else if c == 97 then 7 else if c == 102 then 12 else if c == 118 then 11 else 0
-- one character in [ ]: itself, or [.c.] or [=c=]; to is 0 if it is wrong. g is 1 if a backslash means something there: with a letter as above, \\ is one backslash, \c \d \o \x are refused (GNU has a meaning for them), else it stands for itself
structure Elem where
  c : UInt64
  to : UInt64
def elem (x : List UInt8) (g i e : UInt64) : Elem :=
  let d : UInt64 := if i + 1 < e then rd x (i + 1) else 0
  if i < e && rd x i != 10 then
    if rd x i == 91 && d == 58 then { c := 0, to := 0 } else
    if rd x i == 91 && (d == 46 || d == 61) then
      (if i + 4 < e && rd x (i + 2) != 10 && rd x (i + 3) == d && rd x (i + 4) == 93 then { c := rd x (i + 2), to := i + 5 } else { c := 0, to := 0 })
    else if g == 1 && rd x i == 92 then
      (if letter d != 0 then { c := letter d, to := i + 2 } else if d == 92 then { c := 92, to := i + 2 } else if d == 99 || d == 100 || d == 111 || d == 120 then { c := 0, to := 0 } else { c := 92, to := i + 1 })
    else { c := rd x i, to := i + 1 }
  else { c := 0, to := 0 }
-- what stands in [ ], from i on; s is where it starts. i is 0 if it is wrong
def items : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cur
  | 0, x, g, f, s, i, e, b => { b := b, i := 0 }
  | n + 1, x, g, f, s, i, e, b =>
    if i < e then
      if rd x i == 93 && i != s then { b := b, i := i + 1 } else
      let k : UInt64 := classAt x i
      let j : UInt64 := if k == 12 then i + 10 else i + 9
      if k != 0 && j ≤ e then items n x g f s j e (addClass 256 f k 0 b) else
      if rd x i == 45 && i != s && rd x (i + 1) != 93 then { b := b, i := 0 } else
      let p := elem x g i e
      if p.to == 0 then { b := b, i := 0 } else
      if p.to + 1 < e && rd x p.to == 45 && rd x (p.to + 1) != 93 then
        let q := elem x g (p.to + 1) e
        if q.to == 0 || q.c < p.c then { b := b, i := 0 } else items n x g f s q.to e (addRange 256 f p.c q.c b)
      else items n x g f s p.to e (addOne f p.c b)
    else { b := b, i := 0 }
-- the number in the digits from i on, at most 2^40, and where they end
def digits1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Elem
  | 0, x, i, e, a => { c := a, to := i }
  | n + 1, x, i, e, a =>
    if i < e && 48 ≤ rd x i && rd x i ≤ 57 then
      let g : UInt64 := a * 10 + (rd x i - 48)
      digits1 n x (i + 1) e (if g < 1099511627776 then g else 1099511627776)
    else { c := a, to := i }
-- what stands at i. t: 0 wrong, 1 the end, 2 (, 3 ), 4 |, 5 *, 6 from a to c times (2^41: no end), 7 the character a, 8 [ (a is 1 for [^), 9 any character, 10 a place (a: its bit), 11 the class a, or not (c is 1); to: what is next
structure Sign where
  t : UInt64
  a : UInt64
  c : UInt64
  to : UInt64
-- behind { and a to c, at h; z is 1 if there was nothing; in an extended pattern (k is 1) it is a plain { if no } follows
def timesEnd (x : List UInt8) (k i e a c h z : UInt64) : Sign :=
  if k == 1 then
    (if h < e && rd x h == 125 then (if z == 1 || c < a then { t := 0, a := 0, c := 0, to := 0 } else { t := 6, a := a, c := c, to := h + 1 }) else { t := 7, a := 123, c := 0, to := i }) else
  if h + 1 < e && rd x h == 92 && rd x (h + 1) == 125 && z == 0 && a ≤ c then { t := 6, a := a, c := c, to := h + 2 } else { t := 0, a := 0, c := 0, to := 0 }
def times (x : List UInt8) (k i e : UInt64) : Sign :=
  let p := digits1 (len' x) x i e 0
  if p.to < e && rd x p.to == 44 then
    let q := digits1 (len' x) x (p.to + 1) e 0
    timesEnd x k i e p.c (if q.to == p.to + 1 then 2199023255552 else q.c) q.to 0
  else timesEnd x k i e p.c p.c p.to (if p.to == i then 1 else 0)
-- k: 0 basic, 1 extended, 2 plain text; w: 1 for the backslashes of sed and awk (`letter`); d: how many ( are open; s: 2 at the start, 1 behind a ^ there
def oneSign (x : List UInt8) (k w d s i e : UInt64) : Sign :=
  if !(i < e) then { t := if d == 0 then 1 else 0, a := 0, c := 0, to := i } else
  let c : UInt64 := rd x i
  let j : UInt64 := i + 1
  if c == 10 then { t := if d == 0 then 4 else 0, a := 0, c := 0, to := j } else
  if k == 2 then { t := 7, a := c, c := 0, to := j } else
  if c == 46 then { t := 9, a := 0, c := 0, to := j } else
  if c == 91 then (if j < e && rd x j == 94 then { t := 8, a := 1, c := 0, to := j + 1 } else { t := 8, a := 0, c := 0, to := j }) else
  if c == 92 then
    if !(j < e) then { t := 0, a := 0, c := 0, to := 0 } else
    let g : UInt64 := rd x j
    let h : UInt64 := j + 1
    if g == 10 || 49 ≤ g && g ≤ 57 then { t := 0, a := 0, c := 0, to := 0 } else
    if w == 1 && (letter g != 0 || g == 99 || g == 100 || g == 111 || g == 120 || g == 39 || g == 96) then (if letter g != 0 then { t := 7, a := letter g, c := 0, to := h } else { t := 0, a := 0, c := 0, to := 0 }) else
    if g == 119 || g == 87 then { t := 11, a := 13, c := if g == 87 then 1 else 0, to := h } else
    if g == 115 || g == 83 then { t := 11, a := 6, c := if g == 83 then 1 else 0, to := h } else
    if g == 60 then { t := 10, a := 4, c := 0, to := h } else
    if g == 62 then { t := 10, a := 8, c := 0, to := h } else
    if g == 98 then { t := 10, a := 16, c := 0, to := h } else
    if g == 66 then { t := 10, a := 32, c := 0, to := h } else
    if k == 1 then { t := 7, a := g, c := 0, to := h } else
    if g == 40 then { t := 2, a := 0, c := 0, to := h } else
    if g == 41 then { t := if d == 0 then 0 else 3, a := 0, c := 0, to := h } else
    if g == 124 then { t := 4, a := 0, c := 0, to := h } else
    if s == 0 && g == 123 then times x k h e else
    if s == 0 && g == 43 then { t := 6, a := 1, c := 2199023255552, to := h } else
    if s == 0 && g == 63 then { t := 6, a := 0, c := 1, to := h } else
    { t := 7, a := g, c := 0, to := h } else
  if k == 0 then
    if c == 42 && s == 0 then { t := 5, a := 0, c := 0, to := j } else
    if c == 94 && s == 2 then { t := 10, a := 1, c := 0, to := j } else
    if c == 36 && (!(j < e) || rd x j == 10 || rd x j == 92 && j + 1 < e && (rd x (j + 1) == 41 || rd x (j + 1) == 124)) then { t := 10, a := 2, c := 0, to := j } else
    { t := 7, a := c, c := 0, to := j } else
  if c == 42 then { t := 5, a := 0, c := 0, to := j } else
  if c == 94 then { t := 10, a := 1, c := 0, to := j } else
  if c == 36 then { t := 10, a := 2, c := 0, to := j } else
  if c == 40 then { t := 2, a := 0, c := 0, to := j } else
  if c == 41 && d != 0 then { t := 3, a := 0, c := 0, to := j } else
  if c == 124 then { t := 4, a := 0, c := 0, to := j } else
  if c == 123 then times x k j e else
  if c == 43 then { t := 6, a := 1, c := 2199023255552, to := j } else
  if c == 63 then { t := 6, a := 0, c := 1, to := j } else
  { t := 7, a := c, c := 0, to := j }
-- in an extended pattern a `?` behind `*`, `+`, `?` or `{ }` asks for the shortest match; that is refused (t is 0)
def sign (x : List UInt8) (k w d s i e : UInt64) : Sign :=
  let g := oneSign x k w d s i e
  if k == 1 && (g.t == 5 || g.t == 6) && g.to < e && rd x g.to == 63 then { t := 0, a := 0, c := 0, to := 0 } else g
-- append what the sign t at a, c, to stands for: one character, a set, a place
def small (a t : UInt64) (b : Buf) : Buf := bpush (bpush (bpush (bpush (bpush b 0) 0) 0) a) t
def atom (x : List UInt8) (w f t a c to e : UInt64) (b : Buf) : Cur :=
  if t == 7 then (if f == 1 && otherCase a != a then { b := endSet 0 (addOne 1 a (newSet b)), i := to } else { b := small a 0 b, i := to }) else
  if t == 8 then
    let r := items (len' x) x w f to to e (newSet b)
    let j := r.i
    { b := endSet a r.b, i := j } else
  if t == 9 then { b := endSet 1 (newSet b), i := to } else
  if t == 10 then { b := small a 5 b, i := to } else
  if a == 13 then { b := endSet c (addByte 95 (addClass 256 f 3 0 (newSet b))), i := to } else { b := endSet c (addClass 256 f a 0 (newSet b)), i := to }
-- the last two patterns, the second from p on, become one after the other; or one or the other
def after (p : UInt64) (b : Buf) : Buf := let k : UInt64 := bsize b - p; bpush (bpush (bpush (bpush b 0) 0) k) 2
def orElse (p : UInt64) (b : Buf) : Buf := let k : UInt64 := bsize b - p; bpush (bpush (bpush (bpush b 0) 0) k) 3
-- append the numbers p .. q - 1 of the buffer
def dup : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, p, q, b => b
  | n + 1, p, q, b => if p < q then dup n (p + 1) q (bpush b (bget b p)) else b
-- g is 1: or the empty text; 2: any number of times
def loose (g : UInt64) (b : Buf) : Buf := if g == 0 then b else if g == 1 then (let k : UInt64 := bsize b; orElse k (bpush b 6)) else bpush (bpush (bpush b 0) 0) 4
-- k times more the pattern p .. q - 1 behind the last one
def more : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, p, q, k, g, b => b
  | n + 1, p, q, k, g, b => if k == 0 then b else let h : UInt64 := bsize b; more n p q (k - 1) g (after h (loose g (dup 65536 p q b)))
-- the length of a pattern a to c times, if it is s once, each with 4 more
def timesLen (s a c : UInt64) : UInt64 := if c == 2199023255552 then a * s + s + 3 else if c == 0 then s + 10 else a * s + (c - a) * (s + 5)
-- the last pattern, from p on, a to c times
def repeated (p a c : UInt64) (b : Buf) : Buf :=
  let q : UInt64 := bsize b
  if c == 2199023255552 then (if a == 0 then loose 2 b else more 1 p q 1 2 (more 65536 p q (a - 1) 0 b)) else
  if a == 0 then (if c == 0 then loose 1 (after q (bpush b 7)) else more 65536 p q (c - 1) 1 (loose 1 b)) else more 65536 p q (c - a) 1 (more 65536 p q (a - 1) 0 b)
-- one pattern from i on, up to the end or its ). It is refused if repetitions make the buffer longer than about z. In the buffer: what stands before the last |, then, from p on, what stands before the last character, then, from q on, the last character
def reads : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cur
  | 0, x, k, w, f, z, d, s, p, q, i, e, b => { b := b, i := 0 }
  | n + 1, x, k, w, f, z, d, s, p, q, i, e, b =>
    let g := sign x k w d s i e
    if g.t == 0 then { b := b, i := 0 } else
    if g.t == 5 then reads n x k w f z d 0 p q g.to e (loose 2 b) else
    if g.t == 6 then
      let h : UInt64 := bsize b - q
      if 65536 < h || z < q + timesLen (h + 4) g.a g.c then { b := b, i := 0 } else reads n x k w f z d 0 p q g.to e (repeated q g.a g.c b) else
    let b := after q b
    if g.t == 1 || g.t == 3 then { b := orElse p b, i := g.to } else
    if g.t == 4 then
      let b := orElse p b
      let h : UInt64 := bsize b
      reads n x k w f z d 2 h (h + 1) g.to e (bpush (bpush b 6) 6) else
    let h : UInt64 := bsize b
    if g.t == 2 then
      if w == 0 then
        let r := reads n x k w f z (d + 1) 2 (h + 1) (h + 2) g.to e (bpush (bpush (bpush b 7) 6) 6)
        let j := r.i
        if j == 0 then { b := r.b, i := 0 } else reads n x k w f z d 0 p h j e r.b else
      let r := reads n x k w f z (d + 1) 2 (h + 6) (h + 7) g.to e (bpush (bpush (bpush (small ((e - g.to) * 256 + 304) 5 b) 7) 6) 6)
      let j := r.i
      if j == 0 then { b := r.b, i := 0 } else reads n x k w f z d 0 p h j e (after (h + 5) r.b) else
    let r := atom x w f g.t g.a g.c g.to e b
    let j := r.i
    if j == 0 then { b := r.b, i := 0 } else reads n x k w f z d (if g.t == 10 && g.a == 1 then 1 else 0) p h j e r.b
