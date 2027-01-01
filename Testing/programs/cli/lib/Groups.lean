-- where a group of a pattern matched, by the rule of POSIX: of all ways to match, the one where each part, from the left, is as long as possible; of a group in a repetition the last round counts, and each round forgets the groups inside it; a round that is not needed is not empty (XBD 9.3.6).
-- The pattern stands twice in the buffer b, the second time h numbers further on. The text is 0 .. e - 1 of the buffer s
def leftEnd (b : Buf) (z : UInt64) : UInt64 := z - 4 - bget b (z - 2)
-- 1 if the pattern that ends before z is two parts, one after the other, and not a mark with its group
def linked (b : Buf) (z : UInt64) : UInt64 :=
  if bget b (z - 1) != 2 then 0 else
  let p : UInt64 := leftEnd b z
  if bget b (p - 1) == 5 && 255 < bget b (p - 2) then 0 else 1
-- a row of parts a b c stands as ((a b) c); m more than c
def links : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, z, m => m
  | n + 1, b, z, m => if linked b z == 1 then links n b (leftEnd b z) (m + 1) else m
def lefts : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, z, m => z
  | n + 1, b, z, m => if m == 0 then z else lefts n b (leftEnd b z) (m - 1)
-- the part with m others behind it
def part (b : Buf) (z m : UInt64) : UInt64 := let p : UInt64 := lefts 65536 b z m; if linked b p == 1 then p - 4 else p
-- the last m parts read the byte c. y: the mark that comes out of the part before them after c; fin: the mark that comes out behind the last one
def feed : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Run
  | 0, z, m, y, c, w, b => { b := b, nul := 0, fin := y, live := 0 }
  | n + 1, z, m, y, c, w, b =>
    if m == 0 then { b := b, nul := 0, fin := y, live := 0 } else
    let r := feed n (leftEnd b z) (m - 1) y c w b
    let o := r.fin
    let u := pass 65536 (z - 4) (bget r.b (z - 3)) c w r.b
    let f := larger u.fin (if u.nul == 1 then o else 0)
    { b := bset u.b (z - 3) o, nul := 0, fin := f, live := 0 }
-- what comes behind a part: with t = 1 any number of times the pattern that ends before z, x: the mark before c; else the last m parts of it
def behind (z t m x y c w : UInt64) (b : Buf) : Run :=
  if t == 1 then
    let u := pass 65536 z x c w b
    let f := larger u.fin y
    { b := u.b, nul := 0, fin := f, live := 0 }
  else feed 65536 z m y c w b
structure Cut where
  b : Buf
  k : UInt64
-- the part that ends before a began at the start; at the place l; f: 1 at the start; x: l + 1 if the part can end here; k: the largest such number from which the rest gets to l
def cutGo : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cut
  | 0, s, e, a, z, t, m, j, l, f, x, k, b => { b := b, k := k }
  | n + 1, s, e, a, z, t, m, j, l, f, x, k, b =>
    if l < j then
      let c : UInt64 := bget s l
      let w := hereIn s 0 (l + 1) e
      let u := pass 65536 a f c w b
      let y : UInt64 := if u.fin == 0 then 0 else l + 2
      let r := behind z t m x y c w u.b
      let g := r.fin
      cutGo n s e a z t m j (l + 1) 0 y g r.b
    else { b := b, k := k }
-- the largest k with: the part fits i .. k - 1 and the rest k .. j - 1; k + 1, or 0 if there is none. With t = 1 the part must not be empty
def cut (s : Buf) (e a z t m i j : UInt64) (b : Buf) : Cut :=
  let w := hereIn s 0 i e
  let u := pass 65536 a 0 256 w b
  let y : UInt64 := if u.nul == 1 && t == 0 then i + 1 else 0
  let r := behind z t m 0 y 256 w u.b
  let g := r.fin
  cutGo 1099511627776 s e a z t m j i 1 y g r.b
-- the same, quick for one byte and for a place; q: the part, as it stands in the first copy
def cutPart (s : Buf) (e h q z m i j : UInt64) (b : Buf) : Cut :=
  let t : UInt64 := bget b (q - 1)
  if t < 2 then { b := b, k := i + 2 } else if 4 < t then { b := b, k := i + 1 } else cut s e (q + h) z 0 m i j b
structure Found where
  b : Buf
  p : UInt64
  q : UInt64
-- 1 if the group with the mark v is in the pattern that ends before z
def holds : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, z, v => 1
  | n + 1, b, z, v =>
    let t : UInt64 := bget b (z - 1)
    if t == 2 || t == 3 then (if holds n b (leftEnd b z) v == 1 then 1 else holds n b (z - 4) v) else
    if t == 4 then holds n b (z - 3) v else
    if t == 5 && bget b (z - 2) / 256 == v then 1 else 0
-- the pattern that ends before z matched i .. j - 1; where did the group with the mark v? p, q: what is known so far. m: 0, or only the last m parts matched there
def walk : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Found
  | 0, s, e, h, v, z, m, i, j, p, q, b => { b := b, p := p, q := q }
  | n + 1, s, e, h, v, z, m, i, j, p, q, b =>
    if holds 65536 b z v == 0 then { b := b, p := p, q := q } else
    let t : UInt64 := bget b (z - 1)
    if t == 2 then
      if linked b z == 0 then
        (if bget b (leftEnd b z - 2) / 256 == v then walk n s e h v (z - 4) 0 i j i j b else walk n s e h v (z - 4) 0 i j 0 0 b) else
      if m == 0 then walk n s e h v z (links 65536 b z 0 + 1) i j p q b else
      let a := part b z (m - 1)
      if m == 1 then walk n s e h v a 0 i j p q b else
      let r := cutPart s e h a z (m - 1) i j b
      let k : UInt64 := r.k - 1
      let f := walk n s e h v a 0 i k p q r.b
      let p1 := f.p
      let q1 := f.q
      walk n s e h v z (m - 1) k j p1 q1 f.b else
    if t == 3 then
      -- the empty text, where the other side is "or nothing" (6 is its number): a round that is not needed
      if i == j && bget b (z - 5) == 6 then { b := b, p := p, q := q } else
      let a := leftEnd b z
      let r := cut s e (a + h) z 0 0 i j b
      let k := r.k
      if k == 0 then walk n s e h v (z - 4) 0 i j p q r.b else walk n s e h v a 0 i j p q r.b else
    if t == 4 && i < j then
      let r := cut s e (z - 3 + h) z 1 0 i j b
      let k : UInt64 := r.k - 1
      let f := walk n s e h v (z - 3) 0 i k p q r.b
      let p1 := f.p
      let q1 := f.q
      walk n s e h v z 0 k j p1 q1 f.b
    else { b := b, p := p, q := q }
-- the largest mark below v, 0 if there is none
def markBelow : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, z, v => 0
  | n + 1, b, z, v =>
    let t : UInt64 := bget b (z - 1)
    if t == 2 || t == 3 then larger (markBelow n b (leftEnd b z) v) (markBelow n b (z - 4) v) else
    if t == 4 then markBelow n b (z - 3) v else
    if t == 5 && bget b (z - 2) / 256 < v then bget b (z - 2) / 256 else 0
-- the mark of the group number k: the first ( has the largest mark
def markOf : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, z, k, v => v
  | n + 1, b, z, k, v => if k == 0 || v == 0 then v else markOf n b z (k - 1) (markBelow 65536 b z v)
def group (s : Buf) (e h z k i j : UInt64) (b : Buf) : Found :=
  let v : UInt64 := markOf 10 b z k 1099511627776
  if v == 0 then { b := b, p := 0, q := 0 } else walk 1099511627776 s e h v z 0 i j 0 0 b
