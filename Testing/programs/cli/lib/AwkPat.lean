-- awk: patterns. awk's own rules for a backslash become the text of a pattern for lib/ReadIn, in free room of the heap; that becomes the numbers of lib/Pat, and lib/First finds the match
def charNext : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, c, i, e => i
  | n + 1, h, c, i, e => if i < e && bget h i != c then charNext n h c (i + 1) e else i
-- does c mean something in a pattern?
def isMeta (c : UInt64) : UInt64 := if c == 46 || c == 91 || c == 93 || c == 40 || c == 41 || c == 42 || c == 43 || c == 63 || c == 123 || c == 125 || c == 124 || c == 94 || c == 36 || c == 92 then 1 else 0
def plainTo (c t : UInt64) (h : Buf) : Top := if isMeta c == 1 then { h := bset (bset h t 92) (t + 1) c, t := t + 2 } else { h := bset h t c, t := t + 1 }
def setTo (c t : UInt64) (h : Buf) : Top := if c == 10 then { h := bset (bset h t 92) (t + 1) 110, t := t + 2 } else { h := bset (bset (bset (bset (bset h t 91) (t + 1) 46) (t + 2) c) (t + 3) 46) (t + 4) 93, t := t + 5 }
-- the signs that need no backslash and may have one
def isMild (c : UInt64) : UInt64 := if c == 32 || c == 33 || c == 35 || c == 37 || c == 38 || c == 44 || c == 45 || c == 58 || c == 59 || c == 61 || c == 64 || c == 95 || c == 126 then 1 else 0
-- the byte that the backslash at i stands for (256: it is wrong) and what is behind it
def backAt (h : Buf) (i e : UInt64) : Oct :=
  let o := octAt h (i + 1) e
  if o.k != 0 && o.k < 256 then o else
  if !(i + 1 < e) then { k := 256, to := e } else
  let d := bget h (i + 1)
  let b : UInt64 := if isMeta d == 1 || isMild d == 1 then d else slashByte d
  { k := if b == 0 then 256 else b, to := i + 2 }
-- [: [. [= at i
def namedAt (h : Buf) (i e : UInt64) : UInt64 := if bget h i == 91 && i + 1 < e && (bget h (i + 1) == 58 || bget h (i + 1) == 46 || bget h (i + 1) == 61) then 1 else 0
-- a text was written up to t; ok: 0 the pattern is wrong, 1 fine, 3 no room
structure Ere where
  h : Buf
  t : UInt64
  ok : UInt64
-- the pattern i .. e - 1 goes to t, below m. a: 0 outside of [ ], 1 behind the [ or [^, 2 farther in
def ereAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Ere
  | 0, a, i, e, t, m, h => { h := h, t := t, ok := 0 }
  | n + 1, a, i, e, t, m, h =>
    if !(8 < m - t) then { h := h, t := t, ok := 3 } else
    if !(i < e) then { h := h, t := t, ok := if a == 0 then 1 else 0 } else
    let c := bget h i
    if c == 92 then
      let r := backAt h i e
      let b := r.k
      let j := r.to
      if b == 256 then { h := h, t := t, ok := 0 } else
      let r := if a == 0 then plainTo b t h else setTo b t h
      let u := r.t
      ereAt n (if a == 0 then 0 else 2) j e u m r.h
    else if a == 0 then
      if c != 91 then ereAt n 0 (i + 1) e (t + 1) m (bset h t c) else
      if i + 1 < e && bget h (i + 1) == 94 then ereAt n 1 (i + 2) e (t + 2) m (bset (bset h t 91) (t + 1) 94) else ereAt n 1 (i + 1) e (t + 1) m (bset h t 91)
    else if namedAt h i e == 1 then
      let j := charNext 1099511627776 h 93 (i + 2) e
      if !(j < e) then { h := h, t := t, ok := 0 } else
      if !(j + 1 - i < m - t) then { h := h, t := t, ok := 3 } else
      ereAt n 2 (j + 1) e (t + (j + 1 - i)) m (again 1099511627776 i (j + 1) t h)
    else ereAt n (if c == 93 && a != 1 then 0 else 2) (i + 1) e (t + 1) m (bset h t c)
-- The patterns that have been read stand in a buffer v one behind the other: the numbers of lib/Pat, the text, the length of the text, the length of the numbers. A 0 stands in front of the first one, so that a search from the end stops there
def sameAt : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → UInt64
  | 0, h, i, e, v, j => 0
  | n + 1, h, i, e, v, j => if i < e then (if bget h i == bget v j then sameAt n h (i + 1) e v (j + 1) else 0) else 1
-- where the numbers of the pattern with the text i .. e - 1 end, 0 if it is not there; p: where the last one ends
def findPat : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → UInt64
  | 0, h, i, e, v, p => 0
  | n + 1, h, i, e, v, p =>
    let c := bget v (p - 1)
    let l := bget v (p - 2)
    let z : UInt64 := p - 2 - l
    if c == 0 then 0 else if l == e - i && sameAt 1099511627776 h i e v z == 1 then z else findPat n h i e v (z - c)
def addText : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, h, i, e, v => v
  | n + 1, h, i, e, v => if i < e then addText n h (i + 1) e (bpush v (bget h i)) else v
-- the pattern with the text i .. e - 1, which ends before z in v; ok: 0 it is wrong or too large, 1 fine, 3 no room. t .. m - 1 is free
structure Comp where
  h : Buf
  v : Buf
  z : UInt64
  ok : UInt64
def compile (i e t m : UInt64) (h v : Buf) : Comp :=
  let z := findPat 1099511627776 h i e v (bsize v)
  if z != 0 then { h := h, v := v, z := z, ok := 1 } else
  if charNext 1099511627776 h 0 i e < e then { h := h, v := v, z := 0, ok := 0 } else
  let r := ereAt 1099511627776 0 i e t m h
  let u := r.t
  let k := r.ok
  if k != 1 then { h := r.h, v := v, z := 0, ok := k } else
  let b := bsize v
  if 1500000 < b then { h := r.h, v := v, z := 0, ok := 3 } else
  let h := bset r.h u 0
  let y := readsIn 2000000 h 1 1 0 (b + 65536) 0 2 (b + 1) (b + 2) t u (bpush (bpush (bpush v 7) 6) 6)
  let j := y.i
  let z := bsize y.b
  if j == 0 || 65532 < z - b then { h := h, v := y.b, z := 0, ok := 0 } else
  { h := h, v := bpush (bpush (addText 1099511627776 h i e y.b) (e - i)) (z - b), z := z, ok := 1 }
-- the end of the pattern in the text of a program: the / that is not behind a backslash; 0 if there is none in the line
def slashEnd : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => 0
  | n + 1, h, i, e =>
    if !(i < e) then 0 else
    let c := bget h i
    if c == 47 then i else if c == 10 then 0 else
    if c != 92 then slashEnd n h (i + 1) e else
    if i + 1 < e && bget h (i + 1) != 10 then slashEnd n h (i + 2) e else 0
