import Depfree.KnotB
import Depfree.LevelEquiv

/-! DEPFREE defeq pilot (FABLE), (B) form: definitional equality on a SMALL slice, as ONE self-recursive def on
fuel dispatching on an op word, in the style of `k48` (KnotB.lean).

`e60 n et cb vb pt c op l f d x y a`, state tuple `a = (mt, s, ht, na, v)` as in `k48`. A RESULT is the word `v`:
`1` = defeq, `0` = not defeq, `U` = give-up. Every op first propagates `v = U`. `l` is the knot level of the record
the body runs against (`defeqBodyI .verified (coreKnotI .verified fe l) fe d a b`), `f` the lazy-delta loop budget
(data, as in `k48`). Knot calls (`r.whnfCore true`) are calls of `k48` op 0 with `q = 1` at level `l`; in the full
knot they become self-calls (`e60`'s ops join `k48`'s op word).

The slice: `defeq a b` with `b` a SORT.
* 0 BODY   `x`, `y` = the nodes of `a`, `b`. Node-id equality → 1 (hash-consing: same node ⇔ same Expr). `b` not a
           sort → U (pilot). `a` a sort → `q17` on the two levels (quickDefEqI's sort arm); `q17` CONSUMES its arena (B2's ownership
           stage rejects `q17 s …` followed by a use of `s`), so it runs on a copy (`b17`), guarded by `bsize s < 2^32`. Else proof irrelevance is
           off (`notProofFast (sort _)`), and `a' ← whnfCore true a` (then op 1).
* 1        subject = `a'`; `b' ← whnfCore true b` (then op 2).
* 2        `x` = `a'`, subject = `b'`: swap (then op 3).
* 3 DLOOP  `y` = `b`, subject = `a`: quickDefEqI (node equality, sort/sort by `q17`), then ONE lazy-delta step
           when `a` is a bare constant with a definition and the right number of levels (`unfoldableHeadC`):
           unfold by `c40` (then op 4), budget `f - 1`. Everything else is U (pilot): offsets/literals, apps
           (`reduceNatI`, spines), eta, struct-eta, the stuck paths.
* 4        subject = the unfolded `a₂`: `a₃ ← whnfCore true a₂`, then DLOOP (`deltaQuickI` = DLOOP's quick part).
NOT mirrored yet: the `defeqC` memo (`memoBI`); see Testing/notes/DEPFREE_DEFEQ_PILOT.md. -/

set_option linter.unusedVariables false

-- nk:begin
def e60 : Nat → Buf → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    Buf × Buf × Buf × UInt64 × UInt64 → Buf × Buf × Buf × UInt64 × UInt64
  | 0, et, cb, vb, pt, c, op, l, f, d, x, y, a =>
    (let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    (mt, s, ht, na, 18446744073709551615))
  | n + 1, et, cb, vb, pt, c, op, l, f, d, x, y, a =>
    let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (mt, s, ht, na, v)
    else if op == 0 then
      (if x == y then (mt, s, ht, na, 1)
      else if bget s (3 * y) == 7 then
        (if bget s (3 * x) == 7 then (if bsize s < 4294967296 then (let r := q17 (b17 4294967296 s 0 bnew) na (bget s (3 * x + 1)) (bget s (3 * y + 1)); (mt, s, ht, na, r)) else (mt, s, ht, na, 18446744073709551615))
        else e60 n et cb vb pt c 1 l f d 0 y (k48 4294967296 et cb vb pt c 0 1 l 0 d x 0 0 0 (mt, s, ht, na, x)))
      else (mt, s, ht, na, 18446744073709551615))
    else if op == 1 then
      e60 n et cb vb pt c 2 l f d v 0 (k48 4294967296 et cb vb pt c 0 1 l 0 d y 0 0 0 (mt, s, ht, na, v))
    else if op == 2 then e60 n et cb vb pt c 3 l f d 0 v (mt, s, ht, na, x)
    else if op == 3 then
      (if v == y then (mt, s, ht, na, 1)
      else if bget s (3 * y) == 7 then
        (if bget s (3 * v) == 7 then (if bsize s < 4294967296 then (let r := q17 (b17 4294967296 s 0 bnew) na (bget s (3 * v + 1)) (bget s (3 * y + 1)); (mt, s, ht, na, r)) else (mt, s, ht, na, 18446744073709551615))
        else if bget s (3 * v) == 8 then
          (let o := f38 et cb vb (bget s (3 * v + 1));
          let ln := l47 4294967296 s (bget s (3 * v + 2)) 0;
          if f == 0 then (mt, s, ht, na, 18446744073709551615)
          else if o == 0 then (mt, s, ht, na, 18446744073709551615)
          else if ln == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if bget cb o == 1 then
            (if ln == bget cb (o + 2) then
              (let r := c40 et cb vb s ht na c (bget s (3 * v + 1)) (bget s (3 * v + 2));
              e60 n et cb vb pt c 4 l (f - 1) d 0 y (mt, r))
            else (mt, s, ht, na, 18446744073709551615))
          else (mt, s, ht, na, 18446744073709551615))
        else (mt, s, ht, na, 18446744073709551615))
      else (mt, s, ht, na, 18446744073709551615))
    else if op == 4 then
      e60 n et cb vb pt c 3 l f d 0 y (k48 4294967296 et cb vb pt c 0 1 l 0 d v 0 0 0 (mt, s, ht, na, v))
    else (mt, s, ht, na, 18446744073709551615)
-- nk:end
