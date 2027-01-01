-- the first match, and of those that begin there the longest, in a text that stands in a buffer s
-- as `here` in lib/Pat
def hereIn (s : Buf) (i j e : UInt64) : UInt64 :=
  let p : UInt64 := if i < j then wordByte (bget s (j - 1)) else 0
  let q : UInt64 := if j < e then wordByte (bget s j) else 0
  (if i == j then 1 else 0) + (if j == e then 2 else 0) + (if p == q then 32 else if p == 0 then 20 else 24) + (if p == 0 then 64 else 0) + (if q == 0 then 128 else 0)
-- k is 0 if there is none; it begins at e + 1 - k and ends before t
structure Span where
  b : Buf
  k : UInt64
  t : UInt64
-- at the place j; u, f, v: what `pass` says; k, t: the best one so far. It stops when nothing can be better
def far : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Span
  | 0, s, z, i, j, e, u, f, v, k, t, b => { b := b, k := k, t := t }
  | n + 1, s, z, i, j, e, u, f, v, k, t, b =>
    let c : UInt64 := e + 1 - j
    let g : UInt64 := larger f (if u == 1 then c else 0)
    let y : UInt64 := if g != 0 && k ≤ g then 1 else 0
    let t : UInt64 := if y == 1 then j else t
    let k : UInt64 := if y == 1 then g else k
    if j < e && !(v < k && c < k) then
      let r := pass 65536 z c (bget s j) (hereIn s i (j + 1) e) b
      let rn := r.nul
      let rf := r.fin
      let rv := r.live
      far n s z i (j + 1) e rn rf rv k t r.b
    else { b := b, k := k, t := t }
-- the text is i .. e - 1, the match begins at j or later
def first (s : Buf) (z i j e : UInt64) (b : Buf) : Span :=
  let r := pass 65536 z 0 256 (hereIn s i j e) b
  let rn := r.nul
  far 1099511627776 s z i j e rn 0 0 0 0 r.b
