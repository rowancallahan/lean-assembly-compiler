/- Nano/Ownership/Drop: **the ownership stage with frees**: it finds the kinds of the slots (Own), puts a `free` where a list is still owned at the end of a path, and
checks the result.  The first half (w4 .. w26) decides what is written and is not trusted: a mistake there costs memory, or the program is compiled without frees.  The
second half (w17, w29 .. o41) is what the proof is about (DropP): a def is either the one of the input, verified while it is looked at, or a new one that passes the
ownership check, the eraser (Erase: without its names and frees it is the def of the input) and the check of the scopes. -/
import Nano.Ownership.Erase
set_option linter.unusedVariables false
namespace C

/-! `e`: 1 next new slot, 2 the words of x up to here are in z, 4 = named temporaries to free; from 16 five tables side by side: by depth the place in z and in x where
the node began, the kinds of the new slots, the call that reads a new slot, by depth the place of a call's own words in z -/
/-- 1 iff among the n nodes from word i on a call or a prim could read a list that has no name -/
def w4 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, n => 0
  | m + 1, x, i, n =>
    if n == 0 then 0 else
    let c := bget x i;
    let k := i + w2 x i;
    if (if c == 9 then (if ((bget x (i + 1) ||| k1) ^^^ 7) == 0 then bget x k ^^^ 2 else 0) else if c == 8 then 1 else k0) == 0 then w4 m x k (n - 1 + w1 x i) else 1
/-- append q[j ..], n words -/
def w5 : Nat → Buf → Buf → UInt64 → UInt64 → Buf
  | 0, z, q, j, n => z
  | m + 1, z, q, j, n => if n == 0 then z else w5 m (bpush z (bget q j)) q (j + 1) (n - 1)
/-- z[j ..] moves up by n words (the room is there), from its end b on -/
def w6 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf
  | 0, z, j, b, n => z
  | m + 1, z, j, b, n => if j < b then w6 m (bset z (b + n - 1) (bget z (b - 1))) j (b - 1) n else z
/-- z[j ..] := q -/
def w7 : Nat → Buf → Buf → UInt64 → UInt64 → Buf
  | 0, z, q, j, k => z
  | m + 1, z, q, j, k => if k < bsize q then w7 m (bset z (j + k) (bget q k)) q j (k + 1) else z
/-- 1 iff slot q is named in x[i, j) (or in y = the entries, with a = 4 q + 5) -/
def w8 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, i, j => 0
  | m + 1, x, q, i, j =>
    if i < j then (if bget x i == 2 then (if q - bget x (i + 1) < bget x (i + 2) then 1 else w8 m x q (i + 1) j) else w8 m x q (i + 1) j) else 0
def w9 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, v, q, a, b => 0
  | m + 1, v, q, a, b => if a < b then (if bget v a == q then 1 else w9 m v q (a + 1) b) else 0
/-- `let new := free q;` behind z -/
def w10 (z e : Buf) (q : UInt64) : Buf × Buf :=
  let r := bget e 1;
  (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush z 5) r) 1) 9) 10) 2) q) 1, w0 (bset e 1 (r + 1)) (18 + 5 * r) 0)
/-- slot q is freed: in g, before the end of the path, or for c = 1 in h, behind it -/
def w49 (e g h : Buf) (q c : UInt64) : Buf × (Buf × Buf) :=
  if c == 0 then (let (g1, e1) := w10 g e q; (e1, (g1, h))) else (let (h1, e1) := w10 h e q; (e1, (g, h1)))
/-- the end x[i, j) of a path is complete (its entries from a): the live slots [q, b) and those of the frames below, down to a place that is no end (k - 2 is
the next frame, 1 the parameters, 0 none): those that it does not name are freed before it (g), the others behind it (h); c0 = 1: something is freed, so f changed -/
def w12 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → UInt64 → Buf × (Buf × (Buf × (Buf × UInt64)))
  | 0, x, s, f, v, i, j, a, q, b, k, e, g, h, c0 => (f, (e, (g, (h, c0))))
  | m + 1, x, s, f, v, i, j, a, q, b, k, e, g, h, c0 =>
    if q < b then
      let y := bget s 6 + q;
      if (if bget f q == 1 then (if bget f y == 0 then w9 16777216 v (4 * q + 5) a (bget s 7) ^^^ 1 else 0) else k0) == 1 then
        (let (e1, z) := w49 e g h q (w8 16777216 x q i j);
         let (g1, h1) := z;
         w12 m x s (bset f y 1) v i j a (q + 1) b k e1 g1 h1 1)
      else w12 m x s f v i j a (q + 1) b k e g h c0
    else
      let c := bget s (8 * k);
      let d := bget s (8 * k + 2);
      let y := bget s (8 * k + 6);
      let p := (if k == 1 then 1 else if c == 10 then 1 else k0);
      if (if k == 0 then 0 else if p == 1 then 1 else if c == 5 then (if d == 1 then 1 else 0) else if c == 4 then (if 1 < d then 1 else 0) else k0) == 0 then (f, (e, (g, (h, c0))))
      else w12 m x s f v i j a (if p == 1 then 0 else y) (if p == 1 then bget s 2 else if c == 5 then y + bget s (8 * k + 7) else y) (if p == 1 then 0 else k - 1) e g h c0
/-- kinds of the w new slots from r on: y[a ..] -/
def w13 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf
  | 0, e, y, a, r, w => e
  | m + 1, e, y, a, r, w => if w == 0 then e else w13 m (w0 e (18 + 5 * r) (bget y a &&& 3)) y (a + 1) (r + 1) (w - 1)
/-- everything of x before word j is in z -/
def w14 (x z e : Buf) (j : UInt64) : Buf × Buf :=
  let i := bget e 2;
  (w5 16777216 z x i (j - i), bset e 2 j)
/-- behind q, which begins a name, the value z[o ..] comes: if it is a pair of one (`len o` of a built list) it gets a pair of one around it, for the eraser takes one away -/
def w52 (q z : Buf) (o : UInt64) : Buf := if (bget z o ^^^ 6) ||| (bget z (o + 1) ^^^ 1) == 0 then bpush (bpush q 6) 1 else q
/-- `o` = the place in z where the end of a path began, a = its entries, w of them, c = 1: it is CONTINUE; g before it, `let r := it; h; r` around it -/
def w15 (z e y g h : Buf) (o a w c : UInt64) : Buf × Buf :=
  let r := bget e 1;
  let m := bsize h;
  let z0 := (if m == 0 then z else if c == 1 then bset z o 1 else z);
  let g0 := (if m == 0 then g else bpush (bpush (bpush g 5) r) w);
  let g1 := (if m == 0 then g0 else if c == 1 then bpush g0 6 else w52 g0 z0 o);
  let b := bsize z0;
  let n := bsize g1;
  let z1 := w7 16777216 (w6 16777216 (o40 16777216 z0 (b + n)) o b n) g1 o 0;
  if m == 0 then (z1, e) else
  let z2 := w5 16777216 z1 h 0 m;
  (bpush (bpush (bpush (if c == 1 then bpush z2 11 else z2) 2) r) w, bset (w13 256 e y a r w) 1 (r + w))
/-- the entries v[a, b) of an argument: a new list that the call only reads? then slot r .. is marked with the call's place i in x -/
def w21 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, s, f, v, t, a, b, r, i, e => e
  | m + 1, s, f, v, t, a, b, r, i, e =>
    if a < b then
      w21 m s f v t (a + 1) b (r + 1) i (if (if bget v a == 1 then (if o9 s f t (a - o1 s 4) == 2 then 1 else 0) else k0) == 1 then w0 (bset e 4 (bget e 4 + 1)) (19 + 5 * r) i else e)
    else e
/-- the argument at the end of z (entries from a, w of them; o = its place, p = the place of the call's own words) gets a name in front of the call -/
def w22 (z e v : Buf) (o p a w k : UInt64) : Buf × Buf :=
  let r := bget e 1;
  let b := bsize z;
  let q := w5 16777216 (w52 (bpush (bpush (bpush bnew 5) r) w) z o) z o (b - o);
  let n := bsize q;
  let m := o + n;
  let z1 := w7 16777216 (w6 16777216 (o40 16777216 z (m + 3)) p o n) q p 0;
  (bset (bset (bset z1 m 2) (m + 1) r) (m + 2) w, bset (bset (w13 256 e v a r w) 1 (r + w)) (15 + 5 * k) (p + n))
/-- 1 iff x[i, j) names slot q, but not only as the list of a `bsize` or `bget` -/
def w44 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, i, j => 0
  | m + 1, x, q, i, j =>
    if i < j then
      (if (if (bget x i ^^^ 2) ||| (bget x (i + 1) ^^^ q) == 0 then (bget x (i - 2) ^^^ 9) ||| ((bget x (i - 1) ||| k1) ^^^ 7) else 0) == 0 then w44 m x q (i + 1) j else 1)
    else 0
/-- 1 iff x[i, j) names a live list that x[j, b) could use up: an argument that reads it is computed before the ones behind it -/
def w45 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, f, i, j, b, n => 0
  | m + 1, x, f, i, j, b, n =>
    if i < j then
      let q := bget x (i + 1);
      if (if bget x i == 2 then (if q < n then (if bget f q == 1 then (if bget f (n + q) == 0 then w44 16777216 x q j b else 0) else 0) else 0) else k0) == 1 then 1
      else w45 m x f (i + 1) j b n
    else 0
/-- the frees of the new slots [r, b) that the call at i read, behind h -/
def w23 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × Buf
  | 0, h, e, r, b, i => (h, e)
  | m + 1, h, e, r, b, i =>
    if r < b then
      if bget e (19 + 5 * r) == i then (let (h1, e1) := w10 h (bset e 4 (bget e 4 - 1)) r; w23 m h1 e1 (r + 1) b i) else w23 m h e (r + 1) b i
    else (h, e)
/-- the end x[i, j) of a path is complete, k = the depth -/
def w16 (x s f v z e : Buf) (i j k a : UInt64) : Buf × (Buf × (Buf × UInt64)) :=
  let (f1, y1) := w12 16777216 x s f v i j a 0 0 (k + 1) e bnew bnew 0;
  let (e1, y2) := y1;
  let (g, y3) := y2;
  let (h, c0) := y3;
  if c0 == 0 then (f1, (z, (e1, 0))) else
  let (z1, e2) := w14 x z e1 j;
  let o := bget e2 (16 + 5 * k);
  let c := (if bget x i == 11 then 1 else k0);
  let b := bget s 7;
  let (z2, e3) := w15 z1 e2 v g h o (if c == 1 then b else a) (if c == 1 then bget s 2 - 1 else b - a) c;   -- the entries of a CONTINUE are still in v, from b on
  (f1, (z2, (e3, 1)))
/-- a call with named temporaries is complete (v: its result from a on, w words): they are freed behind it -/
def w25 (x z e v : Buf) (n j k a w : UInt64) : Buf × (Buf × UInt64) :=
  let (h, e1) := w23 16777216 bnew e n (bget e 1) (bget e (12 + 5 * k));
  if bsize h == 0 then (z, (e1, 0)) else
  let (z1, e2) := w14 x z e1 j;
  let o := bget e2 (15 + 5 * k);
  let (z2, e3) := w15 z1 e2 v bnew h o a w 0;
  (z2, (e3, 1))
/-- the look before a step: at a node's start its place is noted; where the end of a path, an argument or a prim is complete the def is changed (h = the
phase, k = the depth, j = the cursor, g = the top frame's tag, 10 for the def's body, c = its children done) -/
def w26 (x s f v t z e : Buf) (h k j g c : UInt64) : Buf × (Buf × (Buf × UInt64)) :=
  if h == 0 then
    let o := bsize z + (j - bget e 2);
    let e1 := w0 (w0 e (16 + 5 * k) o) (17 + 5 * k) j;
    (f, (z, (w0 e1 (20 + 5 * k) o, 0)))
  else if h == 1 then
    let i := bget e (17 + 5 * k);
    let d := bget x i;
    let a := (if k == 0 then 0 else bget s (13 + 8 * k));
    if (if g == 8 then 1 else if g == 9 then 1 else k0) == 1 then
      let u := bget e 4;
      let e1 := w21 256 s f v t a (bget s 7) (bget e 1) (bget e (12 + 5 * k)) e;
      if (if bget e1 4 == u then (if d < 3 then 0 else w45 16777216 x f i j (w3 16777216 x j (bget s (9 + 8 * k) - c - 1)) (bget s 6)) else 1) == 0 then (f, (z, (e1, 0))) else
      let (z1, e2) := w14 x z e1 j;
      let (z2, e3) := w22 z1 e2 v (bget e2 (16 + 5 * k)) (bget e2 (15 + 5 * k)) a (bget s 7 - a) k;
      (f, (z2, (e3, 1)))
    else if (if d == 4 then 0 else if d == 5 then 0 else if d == 10 then 0 else if g == 5 then c else if g == 4 then (if 1 < c then 1 else 0) else if g == 10 then 1 else k0) == 0 then (f, (z, (e, 0)))
    else w16 x s f v z e i j k a
  else (f, (z, (e, 0)))
/-- the lists in scope (slots [q, b), then those of the frames below k, 1 = the parameters) that one arm of an `if` used up and the other did not: the second arm is
complete (its entries from a), u = the place of the flags after the first; frees for the first arm go to g, for the second to h -/
def w50 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Buf × (Buf × Buf)
  | 0, s, f, v, a, u, q, b, k, e, g, h => (e, (g, h))
  | m + 1, s, f, v, a, u, q, b, k, e, g, h =>
    if q < b then
      let d := (if w9 16777216 v (4 * q + 5) a (bget s 7) == 1 then 1 else bget f (bget s 6 + q));
      if (if bget f q == 1 then d ^^^ bget f (u + q) else k0) == 1 then
        (let (e1, z) := w49 e g h q (d ^^^ 1);
         let (g1, h1) := z;
         w50 m s f v a u (q + 1) b k e1 g1 h1)
      else w50 m s f v a u (q + 1) b k e g h
    else if k == 0 then (e, (g, h))
    else
      let y := (if k == 1 then 0 else bget s (8 * k + 6));
      w50 m s f v a u y (if k == 1 then bget s 2 else if (bget s (8 * k) ^^^ 5) ||| (bget s (8 * k + 2) ^^^ 1) == 0 then y + bget s (8 * k + 7) else y) (k - 1) e g h
/-- an `if` at depth k - 1 that is a value has both its arms, the second at x[.., j) with the entries from a: `let r := it; h; r` around the arm that did not use a list up -/
def w51 (x s f v z e : Buf) (j k a : UInt64) : Buf × (Buf × UInt64) :=
  let n := bget s 6;
  let (e1, y1) := w50 16777216 s f v a (2 * n + n * bget s (15 + 8 * k)) 0 0 (k + 1) e bnew bnew;
  let (g, h) := y1;
  if bsize g + bsize h == 0 then (z, (e1, 0)) else
  let (z1, e2) := w14 x z e1 j;
  let o := bget e2 (16 + 5 * k);
  let (z2, e3) := (if bsize h == 0 then (z1, e2) else w15 z1 e2 v bnew h o a (bget s 7 - a) 0);
  if bsize g == 0 then (z2, (e3, 1)) else
  let u := bget s (12 + 8 * k);
  let w := bget s (14 + 8 * k) - u;
  let r := bget e3 1;
  let p := w3 16777216 z2 (bget e3 (11 + 5 * k) + 2) 2;
  let q := w5 16777216 (w5 16777216 (w52 (bpush (bpush (bpush bnew 5) r) w) z2 p) z2 p (o - p)) g 0 (bsize g);
  let q1 := w5 16777216 (bpush (bpush (bpush q 2) r) w) z2 o (bsize z2 - o);
  (w7 16777216 (o40 16777216 z2 (p + bsize q1)) q1 p 0, (bset (w13 256 e3 v u r w) 1 (r + w), 1))
/-- one step of the walk (`o30`) with its looks: z = what is written; the last word is 1 if something was changed; if not, this is `o30` -/
def w40 (x s f v t z e : Buf) : Buf × (Buf × (Buf × (Buf × (Buf × UInt64)))) :=
  let k := bget s 4;
  let h := bget s 11;
  let j := bget s 0;
  let g := (if k == 0 then 10 else bget s (8 + 8 * k));
  let c := (if k == 0 then 1 else bget s (10 + 8 * k));
  let (f1, y1) := w26 x s f v t z e h k j g c;
  let (z1, y3) := y1;
  let (e0, q0) := y3;
  let (z0, y5) := (if (h ^^^ 1) ||| ((g ^^^ 4) ||| (c ^^^ 3)) == 0 then w51 x s f1 v z1 e0 j k (bget s (13 + 8 * k)) else (z1, (e0, k0)));
  let (e1, q5) := y5;
  let q1 := q0 ||| q5;
  let (s2, y2) := o30 x s f1 v t;
  let (f2, v2) := y2;
  if (if h == 2 then (if g - 8 < 2 then (if c == bget s2 (9 + 8 * k) then bget e1 4 else 0) else 0) else k0) == 0 then (s2, (f2, (v2, (z0, (e1, q1))))) else
  let a := bget s2 (12 + 8 * k);
  let (z3, y4) := w25 x z0 e1 v2 (bget s2 6) j k a (bget s2 7 - a);
  let (e3, q3) := y4;
  (s2, (f2, (v2, (z3, (e3, q1 ||| q3)))))
/-- the walk `o34` with looks; q = 1: something was changed -/
def w17 : Nat → Buf → Buf → Buf → Buf → Buf → Buf → Buf → UInt64 → Buf × (Buf × (Buf × (Buf × (Buf × UInt64))))
  | 0, x, s, f, v, t, z, e, q => (o5 s, (f, (v, (z, (e, q)))))
  | n + 1, x, s, f, v, t, z, e, q =>
    if bget s 1 == 1 then (s, (f, (v, (z, (e, q)))))
    else if bget s 5 == 1 then (s, (f, (v, (z, (e, q)))))
    else
      let (s1, y1) := w40 x s f v t z e;
      let (f1, y2) := y1;
      let (v1, y3) := y2;
      let (z1, y4) := y3;
      let (e1, q1) := y4;
      w17 n x s1 f1 v1 t z1 e1 (q ||| q1)
/-- the kinds of the new slots [n, m) behind those of the old ones in f -/
def w18 : Nat → Buf → Buf → UInt64 → UInt64 → Buf
  | 0, f, e, j, m => f
  | c + 1, f, e, j, m => if j < m then w18 c (o0 f j (bget e (18 + 5 * j))) e (j + 1) m else f
/-- one of the slots [j, n) is owned -/
def w19 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, f, j, n => 0
  | m + 1, f, j, n => if j < n then (if bget f j == 1 then 1 else w19 m f (j + 1) n) else 0
/-- 1 iff the words of x from i on are LOCAL 0 p: the body of an identity -/
def w36 (x : Buf) (i p : UInt64) : UInt64 := if (((bget x i ^^^ 2) ||| bget x (i + 1)) ||| (bget x (i + 2) ^^^ p)) == 0 then 1 else k0
/-- the table with the entry of def d (parameters f[0, p), results c[0, r)) complete -/
def w37 (t f c : Buf) (p r : UInt64) : Buf := o37 16777216 (o37 16777216 t f 0 p 0) c 0 r 0
/-- a def that was changed: y = its new body from word 6 on, m slots with the kinds f; the def of x at word i, n slots.  It is written behind z and checked there, the
words that go out; the answer is as that of `w29` -/
def w38 (x z y f t : Buf) (i p n m r d : UInt64) : Buf × (Buf × (Buf × (Buf × Buf))) :=
  let j := bsize z + 6;
  let z1 := bpush (w5 1099511627776 (bpush (bpush (bpush (bpush (bpush (bpush z 20) (bget x (i + 1))) p) m) (bget x (i + 4))) r) y 6 (bsize y - 6)) 21;
  if (if m < 1048576 then (if m < n then 0 else if bsize z1 < 1073741824 then
      (if w3 16777216 z1 j 1 == bsize z1 - 1 then (if w24 16777216 x z1 n (i + 6) j 1 0 bnew == 1 then w33 16777216 z1 j 1 n p d bnew else 0) else 0) else 0) else k0) == 1 then
    let t1 := bset t (4096 + d) (w36 z1 j p);
    let a1 := bset (bset (bset (bset (o40 64 bnew 16) 2 p) 6 m) 12 j) 13 d;
    let (a2, z2) := o35 z1 a1 (o42 2097152 bnew f 0 m) bnew t1 0;
    let (b2, c2) := z2;
    if bget a2 1 == 1 then (z1, (a2, (b2, (c2, t1)))) else
    if bget a2 7 == r then
      let t2 := w37 t1 b2 c2 p r;
      (z1, (bset (bset a2 0 (w3 1099511627776 x (i + 6) 1 + 1)) 13 (d + 1), (b2, (c2, t2))))
    else (z1, (o5 a2, (b2, (c2, t1))))
  else (z1, (bset (bset (o40 64 bnew 16) 1 1) 13 d, (bnew, (bnew, t))))
/-- the def of x at word i is verified (registers a4, kinds b4, entries c4): it goes behind z, its entry into the table -/
def w39 (x z a4 b4 c4 t1 : Buf) (i p r d : UInt64) : Buf × (Buf × (Buf × (Buf × Buf))) :=
  let j := bget a4 0;
  if bget a4 1 == 1 then (z, (a4, (b4, (c4, t1)))) else
  if (if bget x j == 21 then (if bget a4 7 == r then 1 else 0) else k0) == 1 then
    let t2 := w37 t1 b4 c4 p r;
    (w5 1099511627776 z x i (j + 1 - i), (bset (bset a4 0 (j + 1)) 13 (d + 1), (b4, (c4, t2))))
  else (z, (o5 a4, (b4, (c4, t1))))
/-- the inference of the def at word i, u = its place in the table, h = the parameters known to be lists -/
def w41 (x s f v t h : Buf) (i d u : UInt64) : Buf × (Buf × Buf) :=
  let p := bget x (i + 2);
  let n := bget x (i + 3);
  let s1 := bset (bset (bset (bset (bset (bset (bset s 1 0) 14 0) 2 p) 3 (bget x (i + 5))) 6 n) 12 (i + 6)) 13 d;
  o36 1000 x s1 (o46 16777216 (o22 16777216 (o22 16777216 f 0 0 0 (2 * n) 3) 0 0 0 p 4) h 0 (u + 2 + p) p) v t
/-- the table with the first half of the entry of def d, at word i of x: its place u, 1 if it gives back its arguments, its sizes, the unused ones of its parameters f -/
def w47 (x t f : Buf) (i d u : UInt64) : Buf :=
  let p := bget x (i + 2);
  o37 16777216 (bpush (bpush (bset (bset t d u) (4096 + d) (w36 x (i + 6) p)) p) (bget x (i + 5))) f 0 p 1
/-- one def (at the cursor of the registers a): kinds by inference on s / f / v, of which only the kinds f2[0, n) are read; the walk that verifies x's def and, for g0 = 1,
looks where a free is missing.  If it changed nothing, x's def goes behind z; else the new one is checked (`w38`) -/
def w29 (x z s f v a b c t h : Buf) (g0 : UInt64) : Buf × (Buf × (Buf × (Buf × (Buf × (Buf × (Buf × Buf)))))) :=
  let i := bget a 0;
  let p := bget x (i + 2);
  let n := bget x (i + 3);
  let r := bget x (i + 5);
  let d := bget a 13;
  let k := (if 1048575 < p then 1 else if 1048575 < n then 1 else if 1048575 < r then 1 else if n < p then 1 else if 4095 < d then 1 else k0);
  if k == 1 then (z, (s, (f, (v, (o5 a, (b, (c, t))))))) else
  let u := bsize t;
  let (s2, z2) := w41 x s f v t h i d u;
  let (f0, v2) := z2;
  let f2 := o50 16777216 f0 p n;
  let t1 := w47 x t f2 i d u;
  let b1 := o42 2097152 b f2 0 n;
  let a1 := bset (bset (bset (bset a 1 0) 2 p) 6 n) 12 (i + 6);
  if g0 &&& (w19 2097152 f2 0 n ||| w4 16777216 x (i + 6) 1) == 1 then
    let e0 := bset (bset (o40 64 bnew 16) 1 n) 2 (i + 6);
    let a2 := bset (bset (bset (bset (bset (bset (bset (bset a1 0 (i + 6)) 4 0) 5 0) 7 0) 8 0) 10 0) 11 0) 9 0;
    let (a3, y1) := w17 16777216 x a2 (o22 16777216 b1 n n 0 n 3) c t1 (o40 8 bnew 6) e0 0;
    let (b3, y2) := y1;
    let (c3, y3) := y2;
    let (y, y4) := y3;
    let (e1, q) := y4;
    if q == 0 then
      let (a4, z5) := (if bget a3 1 == 1 then (a3, (b3, c3)) else o15 16777216 a3 b3 c3 0 (bget a3 7) 0);
      let (b4, c4) := z5;
      let (z6, y5) := w39 x z a4 b4 c4 t1 i p r d;
      (z6, (s2, (f2, (v2, y5))))
    else if bget a3 1 == 1 then (z, (s2, (f2, (v2, (a3, (b3, (c3, t1))))))) else
      let (y6, e2) := w14 x y e1 (bget a3 0);
      let m := bget e2 1;
      let f3 := w18 2097152 f2 e2 n m;
      let (z6, y5) := w38 x z y6 f3 t1 i p n m r d;
      (z6, (s2, (f3, (v2, y5))))
  else
    let (a4, z5) := o35 x a1 b1 c t1 0;
    let (b4, c4) := z5;
    let (z6, y5) := w39 x z a4 b4 c4 t1 i p r d;
    (z6, (s2, (f2, (v2, y5))))
/-- the defs in order: 1 = all accepted, with the program in front; 4096 + d: def d is refused -/
def w30 : Nat → Buf → Buf → Buf → Buf → Buf → Buf → Buf → Buf → Buf → Buf → UInt64 → Buf × UInt64
  | 0, x, z, s, f, v, a, b, c, t, h, g => (z, 0)
  | n + 1, x, z, s, f, v, a, b, c, t, h, g =>
    let i := bget a 0;
    if bget a 1 == 1 then (z, 4096 ||| bget a 13)
    else if i < bsize x then
      (if bget x i == 20 then
        (let (z1, q) := w29 x z s f v a b c t h g;
         let (s1, q1) := q;
         let (f1, q2) := q1;
         let (v1, q3) := q2;
         let (a1, q4) := q3;
         let (b1, q5) := q4;
         let (c1, t1) := q5;
         w30 n x z1 s1 f1 v1 a1 b1 c1 t1 h g)
       else (z, 0))
    else (z, 1)
/-- 1 iff the def at word i keeps the rules with the kinds f2 (its parameters are in the table t) -/
def w46 (x f2 t : Buf) (i d : UInt64) : UInt64 :=
  let p := bget x (i + 2);
  let n := bget x (i + 3);
  let (a, z) := o35 x (bset (bset (bset (bset (o40 64 bnew 16) 2 p) 6 n) 12 (i + 6)) 13 d) (o42 2097152 bnew f2 0 n) bnew t 0;
  bget a 1 ^^^ 1
/-- a refused def alone, with more and more of the parameters from q on taken for lists, all that nothing shows to be a word (y = the kinds before, h = those known, c = the
first one of these): c if that helps, the def is accepted or shows a list to another def; else 0 -/
def w42 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, y, t, h, i, d, u, q, c => 0
  | m + 1, x, y, t, h, i, d, u, q, c =>
    let p := bget x (i + 2);
    if q < p then
      (if bget y q - 1 < 2 then w42 m x y t h i d u (q + 1) c else
       let b := bsize h;
       let h1 := bpush h (u + 2 + p + q);
       let (s1, z) := w41 x (o40 64 bnew 16) bnew bnew t h1 i d u;
       let (f1, v1) := z;
       if bget s1 14 == 1 then w42 m x y t (bset h1 b 0) i d u (q + 1) c else
       let c1 := (if c == 0 then bget h1 b else c);
       if (if bget s1 14 == 0 then w46 x (o50 16777216 f1 p (bget x (i + 3))) t i d else 1) == 1 then c1 else w42 m x y t h1 i d u (q + 1) c1)
    else 0
/-- why a program is refused: the first parameter that is taken for a word and gets a list (its place in the table), found def after def from word i on, by the inference
alone.  A def can be refused only because its callers have not been seen: `let d := (if a < b then p else q); bpush d 1` does not tell that p and q are lists.  If there is
none: g, a parameter that could be a list of the def that is refused, number c; 2 if that def is refused only with its frees -/
def w43 : Nat → Buf → Buf → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, s, f, v, t, h, i, d, c, g => 0
  | m + 1, x, s, f, v, t, h, i, d, c, g =>
    let p := bget x (i + 2);
    let u := bsize t;
    if (if i < bsize x then (if (p ||| bget x (i + 3)) ||| bget x (i + 5) < 1048576 then (if d < 4096 then 0 else 1) else 1) else 1) == 1 then g else
    let (s2, z) := w41 x s f v t h i d u;
    let (f0, v2) := z;
    if 1 < bget s2 14 then bget s2 14 else
    let f2 := o50 16777216 f0 p (bget x (i + 3));
    let t1 := w47 x t f2 i d u;
    let g1 := (if d == c then (if w46 x f2 t1 i d == 1 then 2 else w42 256 x f2 t1 (w5 16777216 bnew h 0 (bsize h)) i d u 0 0) else g);
    w43 m x s2 f2 v2 (w37 t1 f2 v2 p (bget x (i + 5))) h (w3 1099511627776 x (i + 6) 1 + 1) (d + 1) c g1
/-- runs, each with one more parameter known to be a list; 1: accepted, 2: refused only with its frees, 0: refused -/
def w31 : Nat → Buf → Buf → UInt64 → Buf × UInt64
  | 0, x, h, g => (o40 1 bnew 0, 0)
  | n + 1, x, h, g =>
    let (z, r) := w30 16777216 x (bpush bnew 2) (o40 64 bnew 16) bnew bnew (bset (o40 64 bnew 16) 0 1) bnew bnew (o40 8192 bnew 8192) h g;
    if r == 1 then (z, r) else
    let q := (if r == 0 then 0 else w43 16777216 x (o40 64 bnew 16) bnew bnew (o40 8192 bnew 8192) h 1 0 (r - 4096) 0);
    if q < 3 then (z, q &&& 2) else w31 n x (bpush h q) g
/-- **the ownership stage**: the program with its frees, checked; if they are refused, the program without them, checked; else empty -/
def o41 (x : Buf) : Buf :=
  if (if bget x 0 == 2 then (if bsize x < 1099511627776 then 1 else 0) else k0) == 1 then
    (let (z, r) := w31 1000 x bnew 1;
     if r == 0 then bnew else
     if (if r == 1 then (if bsize z < 1073741824 then 1 else 0) else k0) == 1 then z else (let (y, q) := w31 1000 x bnew 0; if q == 1 then y else bnew))
  else bnew

end C
