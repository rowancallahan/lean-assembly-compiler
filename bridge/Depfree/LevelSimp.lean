import Depfree.LevelSubst

/-! DEPFREE M1: `Level.simplify` on the arena.

Like `z3`, the result is built in a second arena `d`; `o[k]` is the `d`-node of `simplify (node k)` or `U`.
`combining x y` (on `d`-nodes): `y4` peels the common `succ`s, the base case applies `combining`'s zero / `max`
rules, `y5` re-wraps the peeled `succ`s. -/

set_option linter.unusedVariables false

-- nk:begin
def y4 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 × UInt64 × UInt64
  | 0, d, x, y, c => (18446744073709551615, y, c)
  | n + 1, d, x, y, c =>
    if bget d (3 * x) == 1 then
      (if bget d (3 * y) == 1 then y4 n d (bget d (3 * x + 1)) (bget d (3 * y + 1)) (c + 1) else (x, y, c))
    else (x, y, c)

def y5 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64 × UInt64
  | 0, d, x, c, u => (d, 18446744073709551615, u)
  | n + 1, d, x, c, u =>
    if c == 0 then (d, x, u) else y5 n (bpush (bpush (bpush d 1) x) 0) u (c - 1) (u + 1)

def g6 (d : Buf) (x y u : UInt64) : Buf × UInt64 × UInt64 :=
  let (f, q) := y4 4294967296 d x y 0;
  let (g, c) := q;
  if f == 18446744073709551615 then (d, 18446744073709551615, u) else
  if bget d (3 * f) == 0 then y5 4294967296 d g c u else
  if bget d (3 * g) == 0 then y5 4294967296 d f c u else
  y5 4294967296 (bpush (bpush (bpush d 2) f) g) u c (u + 1)

def z6 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → Buf × Buf
  | 0, s, o, d, u, p => (o, d)
  | n + 1, s, o, d, u, p =>
    if p < bsize s then
      let t := bget s p;
      let c := bget o (bget s (p + 1));
      let h := bget o (bget s (p + 2));
      if t == 0 then z6 n s (bpush o u) (bpush (bpush (bpush d 0) 0) 0) (u + 1) (p + 3) else
      if t == 4 then z6 n s (bpush o u) (bpush (bpush (bpush d 4) (bget s (p + 1))) 0) (u + 1) (p + 3) else
      if c == 18446744073709551615 then z6 n s (bpush o c) d u (p + 3) else
      if t == 1 then z6 n s (bpush o u) (bpush (bpush (bpush d 1) c) 0) (u + 1) (p + 3) else
      if h == 18446744073709551615 then z6 n s (bpush o h) d u (p + 3) else
      if t == 2 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
      if bget d (3 * c) == 0 then z6 n s (bpush o h) d u (p + 3) else
      if bget d (3 * c) == 1 then
        (if bget d (3 * bget d (3 * c + 1)) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 1 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
          z6 n s (bpush o u) (bpush (bpush (bpush d 3) c) h) (u + 1) (p + 3))
      else
        (if bget d (3 * h) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 1 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
          z6 n s (bpush o u) (bpush (bpush (bpush d 3) c) h) (u + 1) (p + 3))
    else (o, d)
-- nk:end
