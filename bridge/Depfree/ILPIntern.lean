import Depfree.ExprIntern
import Depfree.ExprILP

/-! DEPFREE M3a, step 4: `Expr.instantiateLevelParams` through the interning constructor (ports of `q23`, `x24`,
`x25` in ExprILP.lean).

* `y35` walks a PropWhen name list exactly as `y23` does, but builds NOTHING: it collects the surviving name ids
  (kept names, and the `param` leaves of substituted levels) into a buffer `ib` and ends with a status word
  (0 = a name list, 1 = `never`, 2 = give up).
* `e35` emits the collected ids as a STRICTLY SORTED list (so `Srt` holds and duplicates go): selection from the
  top, each round scans `ib` for the largest id below the last one emitted (`cur`) and conses it in front.
* `q35` = `substPW`: a `never` node is returned as is; otherwise `y35`, then `20` (never) or `e35` from a fresh nil.
* `x36`/`x37`: `x24`/`x25` with the arena state as one tuple `(arena, table, count, value)` (see ExprIntern.lean),
  every node through `m32`. A binder needs `q35` and two builds: frame 9 `[9, tag, ty, body, parent]` is pushed,
  mode 2 builds the helper `[15, body, pw]` from `q35`'s answer, mode 3 the outer node (also for `let`'s frame 8). -/

set_option linter.unusedVariables false

-- nk:begin
def y35 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, kb, ub, s, k, z, m, h, l, ib => bpush ib 2
  | n + 1, kb, ub, s, k, z, m, h, l, ib =>
    if m == 0 then
      (let t := bget s (3 * h);
      if t == 22 then bpush ib 0
      else if t == 21 then
        (let j := y3 4294967296 kb (bget s (3 * h + 1)) 0;
        if j == 18446744073709551615 then bpush ib 2
        else if j < bsize kb then y35 n kb ub s k 0 1 (bget s (3 * h + 2)) (bget ub j) ib
        else y35 n kb ub s k z 0 (bget s (3 * h + 2)) l (bpush ib (bget s (3 * h + 1))))
      else bpush ib 2)
    else
      (let t := bget s (3 * l);
      if t == 1 then bpush ib 1
      else if t == 2 then
        y35 n kb ub s (bpush (bpush k (bget s (3 * l + 2))) z) (bsize k + 1) 1 h (bget s (3 * l + 1)) ib
      else if t == 3 then y35 n kb ub s k z 1 h (bget s (3 * l + 2)) ib
      else if t == 0 then
        (if z == 0 then y35 n kb ub s k z 0 h l ib
        else y35 n kb ub s k (bget k z) 1 h (bget k (z - 1)) ib)
      else if t == 4 then
        (if z == 0 then y35 n kb ub s k z 0 h l (bpush ib (bget s (3 * l + 1)))
        else y35 n kb ub s k (bget k z) 1 h (bget k (z - 1)) (bpush ib (bget s (3 * l + 1))))
      else bpush ib 2)

def e35 : Nat → Buf × Buf × UInt64 × UInt64 → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 →
    Buf × Buf × UInt64 × UInt64
  | 0, a, e, ib, g, cur, best, i =>
    (let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2; (s, ht, na, 18446744073709551615))
  | n + 1, a, e, ib, g, cur, best, i =>
    let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (s, ht, na, 18446744073709551615)
    else if i < g then
      (let b := bget ib i;
      if b < cur then
        (if best == 18446744073709551615 then e35 n (s, ht, na, v) e ib g cur b (i + 1)
        else if best < b then e35 n (s, ht, na, v) e ib g cur b (i + 1)
        else e35 n (s, ht, na, v) e ib g cur best (i + 1))
      else e35 n (s, ht, na, v) e ib g cur best (i + 1))
    else if best == 18446744073709551615 then (s, ht, na, v)
    else e35 n (m32 s ht na e 21 best v) e ib g best 18446744073709551615 0

def q35 (kb ub : Buf) (a : Buf × Buf × UInt64 × UInt64) (e h : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2;
  if bget s (3 * h) == 20 then (s, ht, na, h)
  else
    (let ib := y35 4294967296 kb ub s bnew 0 0 h 0 bnew;
    let st := bget ib (bsize ib - 1);
    if st == 1 then m32 s ht na e 20 0 0
    else if st == 0 then
      e35 4294967296 (m32 s ht na e 22 0 0) e ib (bsize ib - 1) 18446744073709551615 18446744073709551615 0
    else (s, ht, na, 18446744073709551615))

def x36 : Nat → Buf → Buf → Buf × Buf × UInt64 × UInt64 → UInt64 → Buf → UInt64 → UInt64 → UInt64 →
    Buf × Buf × UInt64 × UInt64
  | 0, kb, ub, a, e, k, z, m, x =>
    (let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2; (s, ht, na, 18446744073709551615))
  | n + 1, kb, ub, a, e, k, z, m, x =>
    let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (s, ht, na, 18446744073709551615)
    else if m == 0 then
      (let t := bget s (3 * x);
      if t == 4 then
        (let j := y3 4294967296 kb (bget s (3 * x + 1)) 0;
        if j == 18446744073709551615 then (s, ht, na, 18446744073709551615)
        else if j < bsize kb then x36 n kb ub (s, ht, na, bget ub j) e k z 1 x
        else x36 n kb ub (s, ht, na, x) e k z 1 x)
      else if t == 1 then x36 n kb ub (s, ht, na, v) e (f24 k 0 1 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 7 then x36 n kb ub (s, ht, na, v) e (f24 k 0 7 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 18 then
        x36 n kb ub (s, ht, na, v) e (f24 k 0 18 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 6 then
        x36 n kb ub (s, ht, na, v) e (f24 k 1 6 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2))
      else if t == 8 then
        x36 n kb ub (s, ht, na, v) e (f24 k 1 8 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2))
      else if t == 2 then
        x36 n kb ub (s, ht, na, v) e (f24 k 2 2 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 3 then
        x36 n kb ub (s, ht, na, v) e (f24 k 2 3 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 10 then
        x36 n kb ub (s, ht, na, v) e (f24 k 2 10 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 11 then
        x36 n kb ub (s, ht, na, v) e (f24 k 2 11 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 12 then
        x36 n kb ub (s, ht, na, v) e (f24 k 4 12 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 13 then
        x36 n kb ub (s, ht, na, v) e (f24 k 4 13 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 14 then
        x36 n kb ub (s, ht, na, v) e (f24 k 6 14 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else x36 n kb ub (s, ht, na, x) e k z 1 x)
    else if m == 1 then
      (if z == 0 then (s, ht, na, v)
      else
        (let h := bget k (z - 1);
        let t := bget k z;
        let a := bget k (z + 1);
        let r := bget k (z + 3);
        if h == 0 then x36 n kb ub (m32 s ht na e t v a) e k r 1 x
        else if h == 1 then x36 n kb ub (m32 s ht na e t a v) e k r 1 x
        else if h == 2 then x36 n kb ub (s, ht, na, v) e (f24 k 3 t v 0 r) (bsize k + 1) 0 a
        else if h == 3 then x36 n kb ub (m32 s ht na e t a v) e k r 1 x
        else if h == 4 then x36 n kb ub (s, ht, na, v) e (f24 k 5 t v a r) (bsize k + 1) 0 (bget s (3 * a + 1))
        else if h == 5 then
          x36 n kb ub (q35 kb ub (s, ht, na, v) e (bget s (3 * bget k (z + 2) + 2))) e (f24 k 9 t a v r)
            (bsize k + 1) 2 x
        else if h == 6 then x36 n kb ub (s, ht, na, v) e (f24 k 7 v a 0 r) (bsize k + 1) 0 (bget s (3 * a + 1))
        else if h == 7 then
          x36 n kb ub (s, ht, na, v) e (f24 k 8 t v (bget s (3 * a + 2)) r) (bsize k + 1) 0 (bget s (3 * a + 2))
        else if h == 8 then x36 n kb ub (m32 s ht na e 16 a v) e k z 3 x
        else (s, ht, na, 18446744073709551615)))
    else if m == 2 then x36 n kb ub (m32 s ht na e 15 (bget k (z + 2)) v) e k z 3 x
    else
      (let h := bget k (z - 1);
      if h == 9 then x36 n kb ub (m32 s ht na e (bget k z) (bget k (z + 1)) v) e k (bget k (z + 3)) 1 x
      else if h == 8 then x36 n kb ub (m32 s ht na e 14 (bget k z) v) e k (bget k (z + 3)) 1 x
      else (s, ht, na, 18446744073709551615))

def x37 (kb ub s ht : Buf) (na e x : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  x36 4294967296 kb ub (s, ht, na, 0) e bnew 0 0 x
-- nk:end
