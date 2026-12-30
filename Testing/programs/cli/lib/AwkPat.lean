-- awk: patterns. awk's own rules for a backslash become the text of a pattern for lib/ReadIn, in free room of the heap; that becomes the numbers of lib/Pat, and lib/First finds the match
def charNext : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, c, i, e => i
  | n + 1, h, c, i, e => if i < e && bget h i != c then charNext n h c (i + 1) e else i
-- does c mean something in a pattern?
def isMeta (c : UInt64) : UInt64 := if c == 46 || c == 91 || c == 93 || c == 40 || c == 41 || c == 42 || c == 43 || c == 63 || c == 123 || c == 125 || c == 124 || c == 94 || c == 36 || c == 92 then 1 else 0
def plainTo (c t : UInt64) (h : Buf) : Top := if isMeta c == 1 then { h := bset (bset h t 92) (t + 1) c, t := t + 2 } else { h := bset h t c, t := t + 1 }
def setTo (c t : UInt64) (h : Buf) : Top := if c == 10 then { h := bset (bset h t 92) (t + 1) 110, t := t + 2 } else if c == 92 then { h := bset (bset h t 92) (t + 1) 92, t := t + 2 } else { h := bset h t c, t := t + 1 }
-- the byte that the backslash at i stands for (256: it is wrong) and what is behind it; g is 1 in [ ], where \- is a - too
def backAt (g : UInt64) (h : Buf) (i e : UInt64) : Oct :=
  let o := octAt h (i + 1) e
  if o.k != 0 && o.k < 256 then o else
  if !(i + 1 < e) then { k := 256, to := e } else
  let d := bget h (i + 1)
  let b : UInt64 := if isMeta d == 1 || g == 1 && d == 45 then d else slashByte d
  { k := if b == 0 then 256 else b, to := i + 2 }
-- [: [. [= at i
def namedAt (h : Buf) (i e : UInt64) : UInt64 := if bget h i == 91 && i + 1 < e && (bget h (i + 1) == 58 || bget h (i + 1) == 46 || bget h (i + 1) == 61) then 1 else 0
-- a text was written up to t; i is behind what was read, sp: which of ] (1) ^ (2) - (4) came with a backslash in [ ]; ok: 0 the pattern is wrong, 1 fine, 3 no room
structure Ere where
  h : Buf
  t : UInt64
  i : UInt64
  sp : UInt64
  ok : UInt64
-- what stands in [ ], from i on, up to the ], goes to t, below m. a: 0 nothing has been read, 1 the last sign was a plain -, 2 else
def setAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Ere
  | 0, i, e, a, sp, t, m, h => { h := h, t := t, i := i, sp := sp, ok := 0 }
  | n + 1, i, e, a, sp, t, m, h =>
    if !(i < e) then { h := h, t := t, i := i, sp := sp, ok := 0 } else
    if !(8 < m - t) then { h := h, t := t, i := i, sp := sp, ok := 3 } else
    let c := bget h i
    if c == 92 then
      let r := backAt 1 h i e
      let b := r.k
      let j := r.to
      let x : UInt64 := if b == 93 then 1 else if b == 94 then 2 else if b == 45 then 4 else 0
      let d : UInt64 := if j < e then bget h j else 0
      if b == 256 || x != 0 && (a == 1 || d == 45) || b == 91 && (d == 58 || d == 46 || d == 61) then { h := h, t := t, i := i, sp := sp, ok := 0 } else
      if x != 0 then setAt n j e 2 (sp ||| x) t m h else
      let r := setTo b t h
      let u := r.t
      setAt n j e 2 sp u m r.h
    else if namedAt h i e == 1 then
      let j := charNext 1099511627776 h 93 (i + 2) e
      if !(j < e) then { h := h, t := t, i := i, sp := sp, ok := 0 } else
      if !(j + 1 - i < m - t) then { h := h, t := t, i := i, sp := sp, ok := 3 } else
      setAt n (j + 1) e 2 sp (t + (j + 1 - i)) m (again 1099511627776 i (j + 1) t h)
    else if c == 93 && a != 0 then { h := h, t := t, i := i + 1, sp := sp, ok := 1 } else setAt n (i + 1) e (if c == 45 && a != 0 then 1 else 2) sp (t + 1) m (bset h t c)
-- the signs of sp behind the set: ] stands in front, ^ and - at the end
def setTail (sp t : UInt64) (h : Buf) : Top :=
  let p : UInt64 := if sp &&& 2 == 0 then t else t + 1
  let q : UInt64 := if sp &&& 4 == 0 then p else p + 1
  { h := bset (if sp &&& 4 == 0 then (if sp &&& 2 == 0 then h else bset h t 94) else bset (if sp &&& 2 == 0 then h else bset h t 94) p 45) q 93, t := q + 1 }
-- a set in which nothing stands but a quoted ^ or - or both
def setFew (sp t : UInt64) (h : Buf) : Top :=
  if sp &&& 4 == 0 then { h := bset (bset h t 92) (t + 1) 94, t := t + 2 } else
  if sp &&& 2 == 0 then { h := bset h t 45, t := t + 1 } else { h := bset (bset (bset (bset h t 91) (t + 1) 45) (t + 2) 94) (t + 3) 93, t := t + 4 }
-- a set from behind the [ on: read twice, for the quoted ] stands first
def setR (i e t m : UInt64) (h : Buf) : Ere :=
  let g : UInt64 := if i < e && bget h i == 94 then 1 else 0
  let r := setAt 1099511627776 (i + g) e 0 0 t m h
  let sp := r.sp
  let j := r.i
  let u := r.t
  if r.ok != 1 then r else
  if !(8 < m - t) then { h := r.h, t := t, i := j, sp := sp, ok := 3 } else
  if g == 0 && u == t && sp &&& 1 == 0 then
    let y := setFew sp t r.h
    let u := y.t
    { h := y.h, t := u, i := j, sp := sp, ok := 1 }
  else
  let q : UInt64 := t + 1 + g
  let r := setAt 1099511627776 (i + g) e 0 0 (if sp &&& 1 == 0 then q else q + 1) m (bset (bset (bset r.h t 91) (t + 1) 94) q 93)
  let u := r.t
  if r.ok != 1 then r else
  if !(8 < m - u) then { h := r.h, t := u, i := j, sp := sp, ok := 3 } else
  let y := setTail sp u r.h
  let u := y.t
  { h := y.h, t := u, i := j, sp := sp, ok := 1 }
def ereAt : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Ere
  | 0, i, e, t, m, h => { h := h, t := t, i := i, sp := 0, ok := 0 }
  | n + 1, i, e, t, m, h =>
    if !(8 < m - t) then { h := h, t := t, i := i, sp := 0, ok := 3 } else
    if !(i < e) then { h := h, t := t, i := i, sp := 0, ok := 1 } else
    let c := bget h i
    if c == 92 then
      let r := backAt 0 h i e
      let b := r.k
      let j := r.to
      if b == 256 then { h := h, t := t, i := i, sp := 0, ok := 0 } else
      let r := plainTo b t h
      let u := r.t
      ereAt n j e u m r.h
    else if c == 91 then
      let r := setR (i + 1) e t m h
      let j := r.i
      let u := r.t
      if r.ok != 1 then r else ereAt n j e u m r.h
    else ereAt n (i + 1) e (t + 1) m (bset h t c)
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
  let r := ereAt 1099511627776 i e t m h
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
