import Depfree.ILPIntern

/-! DEPFREE M3b, slice 1: the environment table and `constTyAt`.

* `et` is indexed by name id: `et[i]` = offset `o` of the constant's record in `cb`, 0 = absent (`cb[0]` is a pad
  word, so a record never sits at 0).
* Record header at `o`: `[kind, counter, nLP, lp id_0 … lp id_{nLP-1}, type node, kind fields …]`.
  A record is visible when `counter < vb` (FEnv's `visibleBelow` prefix view).
* `f38` = `FEnv.find?` (returns `o` or 0).
* `c39` = `constTyAtM`'s value: find, copy the level nodes of the `const`'s level list into `ub` (`u38`, at most
  `nLP` of them), copy as many level-param ids into `kb` (`k38`), then `x37`. Truncating both lists to the shorter
  length is exact, since `Level.subst.go` zips (con-leche does not check the lengths at most `constTyAtM` calls). -/

set_option linter.unusedVariables false

-- nk:begin
def f38 (et cb : Buf) (vb i : UInt64) : UInt64 :=
  if i < bsize et then
    (let o := bget et i;
    if o == 0 then 0
    else if bget cb (o + 1) < vb then o
    else 0)
  else 0

def k38 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, cb, p, m, kb => kb
  | n + 1, cb, p, m, kb => if m == 0 then kb else k38 n cb (p + 1) (m - 1) (bpush kb (bget cb p))

def u38 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, s, l, c, ub => ub
  | n + 1, s, l, c, ub =>
    if c == 0 then ub
    else if bget s (3 * l) == 10 then u38 n s (bget s (3 * l + 2)) (c - 1) (bpush ub (bget s (3 * l + 1)))
    else ub

def c39 (et cb : Buf) (vb : UInt64) (s ht : Buf) (na e i l : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let o := f38 et cb vb i;
  if o == 0 then (s, ht, na, 18446744073709551615)
  else
    (let m := bget cb (o + 2);
    if m < 4294967296 then
      (let ub := u38 4294967296 s l m bnew;
      let kb := k38 4294967296 cb (o + 3) (bsize ub) bnew;
      x37 kb ub s ht na e (bget cb (o + 3 + m)))
    else (s, ht, na, 18446744073709551615))
-- nk:end
