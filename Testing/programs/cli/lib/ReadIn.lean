-- the reader of lib/Read for a text in a buffer h of 2000000 numbers; only the low byte of a number counts. proofs/ReadIn.lean: it is the same
def low8 (h : Buf) (i : UInt64) : UInt64 := bget h i &&& 255
def litIn : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, s => 1
  | n + 1, h, i, s => if s == 0 then 1 else if low8 h i == s &&& 255 then litIn n h (i + 1) (s >>> 8) else 0
def classIn (h : Buf) (i : UInt64) : UInt64 :=
  if litIn 8 h i 0x3a5b == 0 then 0 else
  if litIn 8 h (i + 2) 0x5d3a6168706c61 == 1 then 1 else if litIn 8 h (i + 2) 0x5d3a7469676964 == 1 then 2 else if litIn 8 h (i + 2) 0x5d3a6d756e6c61 == 1 then 3 else
  if litIn 8 h (i + 2) 0x5d3a7265707075 == 1 then 4 else if litIn 8 h (i + 2) 0x5d3a7265776f6c == 1 then 5 else if litIn 8 h (i + 2) 0x5d3a6563617073 == 1 then 6 else
  if litIn 8 h (i + 2) 0x5d3a6b6e616c62 == 1 then 7 else if litIn 8 h (i + 2) 0x5d3a74636e7570 == 1 then 8 else if litIn 8 h (i + 2) 0x5d3a746e697270 == 1 then 9 else
  if litIn 8 h (i + 2) 0x5d3a6870617267 == 1 then 10 else if litIn 8 h (i + 2) 0x5d3a6c72746e63 == 1 then 11 else if litIn 8 h (i + 2) 0x5d3a746967696478 == 1 then 12 else 0
def elemIn (h : Buf) (g i e : UInt64) : Elem :=
  let d : UInt64 := if i + 1 < e then low8 h (i + 1) else 0
  if i < e && low8 h i != 10 then
    if low8 h i == 91 && d == 58 then { c := 0, to := 0 } else
    if low8 h i == 91 && (d == 46 || d == 61) then
      (if i + 4 < e && low8 h (i + 2) != 10 && low8 h (i + 3) == d && low8 h (i + 4) == 93 then { c := low8 h (i + 2), to := i + 5 } else { c := 0, to := 0 })
    else if g == 1 && low8 h i == 92 then
      (if letter d != 0 then { c := letter d, to := i + 2 } else if d == 92 then { c := 92, to := i + 2 } else if d == 99 || d == 100 || d == 111 || d == 120 then { c := 0, to := 0 } else { c := 92, to := i + 1 })
    else { c := low8 h i, to := i + 1 }
  else { c := 0, to := 0 }
def itemsIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cur
  | 0, h, g, f, s, i, e, b => { b := b, i := 0 }
  | n + 1, h, g, f, s, i, e, b =>
    if i < e then
      if low8 h i == 93 && i != s then { b := b, i := i + 1 } else
      let k : UInt64 := classIn h i
      let j : UInt64 := if k == 12 then i + 10 else i + 9
      if k != 0 && j ≤ e then itemsIn n h g f s j e (addClass 256 f k 0 b) else
      if low8 h i == 45 && i != s && low8 h (i + 1) != 93 then { b := b, i := 0 } else
      let p := elemIn h g i e
      if p.to == 0 then { b := b, i := 0 } else
      if p.to + 1 < e && low8 h p.to == 45 && low8 h (p.to + 1) != 93 then
        let q := elemIn h g (p.to + 1) e
        if q.to == 0 || q.c < p.c then { b := b, i := 0 } else itemsIn n h g f s q.to e (addRange 256 f p.c q.c b)
      else itemsIn n h g f s p.to e (addOne f p.c b)
    else { b := b, i := 0 }
def digitsIn : Nat → Buf → UInt64 → UInt64 → UInt64 → Elem
  | 0, h, i, e, a => { c := a, to := i }
  | n + 1, h, i, e, a =>
    if i < e && 48 ≤ low8 h i && low8 h i ≤ 57 then
      let g : UInt64 := a * 10 + (low8 h i - 48)
      digitsIn n h (i + 1) e (if g < 1099511627776 then g else 1099511627776)
    else { c := a, to := i }
def timesEndIn (h : Buf) (k i e a c u z : UInt64) : Sign :=
  if k == 1 then
    (if u < e && low8 h u == 125 then (if z == 1 || c < a then { t := 0, a := 0, c := 0, to := 0 } else { t := 6, a := a, c := c, to := u + 1 }) else { t := 7, a := 123, c := 0, to := i }) else
  if u + 1 < e && low8 h u == 92 && low8 h (u + 1) == 125 && z == 0 && a ≤ c then { t := 6, a := a, c := c, to := u + 2 } else { t := 0, a := 0, c := 0, to := 0 }
def timesIn (h : Buf) (k i e : UInt64) : Sign :=
  let p := digitsIn 2000000 h i e 0
  if p.to < e && low8 h p.to == 44 then
    let q := digitsIn 2000000 h (p.to + 1) e 0
    timesEndIn h k i e p.c (if q.to == p.to + 1 then 2199023255552 else q.c) q.to 0
  else timesEndIn h k i e p.c p.c p.to (if p.to == i then 1 else 0)
def oneSignIn (h : Buf) (k w d s i e : UInt64) : Sign :=
  if !(i < e) then { t := if d == 0 then 1 else 0, a := 0, c := 0, to := i } else
  let c : UInt64 := low8 h i
  let j : UInt64 := i + 1
  if c == 10 then { t := if d == 0 then 4 else 0, a := 0, c := 0, to := j } else
  if k == 2 then { t := 7, a := c, c := 0, to := j } else
  if c == 46 then { t := 9, a := 0, c := 0, to := j } else
  if c == 91 then (if j < e && low8 h j == 94 then { t := 8, a := 1, c := 0, to := j + 1 } else { t := 8, a := 0, c := 0, to := j }) else
  if c == 92 then
    if !(j < e) then { t := 0, a := 0, c := 0, to := 0 } else
    let g : UInt64 := low8 h j
    let u : UInt64 := j + 1
    if g == 10 || 49 ≤ g && g ≤ 57 then { t := 0, a := 0, c := 0, to := 0 } else
    if w == 1 && (letter g != 0 || g == 99 || g == 100 || g == 111 || g == 120 || g == 39 || g == 96) then (if letter g != 0 then { t := 7, a := letter g, c := 0, to := u } else { t := 0, a := 0, c := 0, to := 0 }) else
    if g == 119 || g == 87 then { t := 11, a := 13, c := if g == 87 then 1 else 0, to := u } else
    if g == 115 || g == 83 then { t := 11, a := 6, c := if g == 83 then 1 else 0, to := u } else
    if g == 60 then { t := 10, a := 4, c := 0, to := u } else
    if g == 62 then { t := 10, a := 8, c := 0, to := u } else
    if g == 98 then { t := 10, a := 16, c := 0, to := u } else
    if g == 66 then { t := 10, a := 32, c := 0, to := u } else
    if k == 1 then { t := 7, a := g, c := 0, to := u } else
    if g == 40 then { t := 2, a := 0, c := 0, to := u } else
    if g == 41 then { t := if d == 0 then 0 else 3, a := 0, c := 0, to := u } else
    if g == 124 then { t := 4, a := 0, c := 0, to := u } else
    if s == 0 && g == 123 then timesIn h k u e else
    if s == 0 && g == 43 then { t := 6, a := 1, c := 2199023255552, to := u } else
    if s == 0 && g == 63 then { t := 6, a := 0, c := 1, to := u } else
    { t := 7, a := g, c := 0, to := u } else
  if k == 0 then
    if c == 42 && s == 0 then { t := 5, a := 0, c := 0, to := j } else
    if c == 94 && s == 2 then { t := 10, a := 1, c := 0, to := j } else
    if c == 36 && (!(j < e) || low8 h j == 10 || low8 h j == 92 && j + 1 < e && (low8 h (j + 1) == 41 || low8 h (j + 1) == 124)) then { t := 10, a := 2, c := 0, to := j } else
    { t := 7, a := c, c := 0, to := j } else
  if c == 42 then { t := 5, a := 0, c := 0, to := j } else
  if c == 94 then { t := 10, a := 1, c := 0, to := j } else
  if c == 36 then { t := 10, a := 2, c := 0, to := j } else
  if c == 40 then { t := 2, a := 0, c := 0, to := j } else
  if c == 41 && d != 0 then { t := 3, a := 0, c := 0, to := j } else
  if c == 124 then { t := 4, a := 0, c := 0, to := j } else
  if c == 123 then timesIn h k j e else
  if c == 43 then { t := 6, a := 1, c := 2199023255552, to := j } else
  if c == 63 then { t := 6, a := 0, c := 1, to := j } else
  { t := 7, a := c, c := 0, to := j }
def signIn (h : Buf) (k w d s i e : UInt64) : Sign :=
  let g := oneSignIn h k w d s i e
  if k == 1 && (g.t == 5 || g.t == 6) && g.to < e && low8 h g.to == 63 then { t := 0, a := 0, c := 0, to := 0 } else g
def atomIn (h : Buf) (w f t a c to e : UInt64) (b : Buf) : Cur :=
  if t == 7 then (if f == 1 && otherCase a != a then { b := endSet 0 (addOne 1 a (newSet b)), i := to } else { b := small a 0 b, i := to }) else
  if t == 8 then
    let r := itemsIn 2000000 h w f to to e (newSet b)
    let j := r.i
    { b := endSet a r.b, i := j } else
  if t == 9 then { b := endSet 1 (newSet b), i := to } else
  if t == 10 then { b := small a 5 b, i := to } else
  if a == 13 then { b := endSet c (addByte 95 (addClass 256 f 3 0 (newSet b))), i := to } else { b := endSet c (addClass 256 f a 0 (newSet b)), i := to }
def readsIn : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cur
  | 0, h, k, w, f, z, d, s, p, q, i, e, b => { b := b, i := 0 }
  | n + 1, h, k, w, f, z, d, s, p, q, i, e, b =>
    let g := signIn h k w d s i e
    if g.t == 0 then { b := b, i := 0 } else
    if g.t == 5 then readsIn n h k w f z d 0 p q g.to e (loose 2 b) else
    if g.t == 6 then
      let u : UInt64 := bsize b - q
      if 65536 < u || z < q + timesLen (u + 4) g.a g.c then { b := b, i := 0 } else readsIn n h k w f z d 0 p q g.to e (repeated q g.a g.c b) else
    let b := after q b
    if g.t == 1 || g.t == 3 then { b := orElse p b, i := g.to } else
    if g.t == 4 then
      let b := orElse p b
      let u : UInt64 := bsize b
      readsIn n h k w f z d 2 u (u + 1) g.to e (bpush (bpush b 6) 6) else
    let u : UInt64 := bsize b
    if g.t == 2 then
      if w == 0 then
        let r := readsIn n h k w f z (d + 1) 2 (u + 1) (u + 2) g.to e (bpush (bpush (bpush b 7) 6) 6)
        let j := r.i
        if j == 0 then { b := r.b, i := 0 } else readsIn n h k w f z d 0 p u j e r.b else
      let r := readsIn n h k w f z (d + 1) 2 (u + 6) (u + 7) g.to e (bpush (bpush (bpush (small ((e - g.to) * 256 + 304) 5 b) 7) 6) 6)
      let j := r.i
      if j == 0 then { b := r.b, i := 0 } else readsIn n h k w f z d 0 p u j e (after (u + 5) r.b) else
    let r := atomIn h w f g.t g.a g.c g.to e b
    let j := r.i
    if j == 0 then { b := r.b, i := 0 } else readsIn n h k w f z d (if g.t == 10 && g.a == 1 then 1 else 0) p u j e r.b
