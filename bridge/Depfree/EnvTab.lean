import Depfree.ILPIntern

/-! DEPFREE M3b, slice 1: the environment table and `constTyAt`.

* `et` is indexed by name id: `et[i]` = offset `o` of the constant's record in `cb`, 0 = absent (`cb[0]` is a pad
  word, so a record never sits at 0).
* Record header at `o`: `[kind, counter, nLP, lp id_0 … lp id_{nLP-1}, type node, kind fields …]`.
  A record is visible when `counter < vb` (FEnv's `visibleBelow` prefix view).
* `f38` = `FEnv.find?` (returns `o` or 0).
* `c39` = `constTyAtM`'s value: find, copy the level nodes of the `const`'s level list into `ub` (`u38`, at most
  `nLP` of them), copy as many level-param ids into `kb` (`k38`), then `x37`. Truncating both lists to the shorter
  length is exact, since `Level.subst.go` zips (con-leche does not check the lengths at most `constTyAtM` calls).
  The shared tail (copies, then `x37` on a node `x`) is `i39`.
* Kind fields start at `p = o + 4 + nLP`; `g40 cb o k` reads field `k`:
  - defn (kind 1): `[value node, hint (0 opaque, 1 abbrev, 2 regular), height]`;
  - ctor (4): `[numParams, numFields]`;
  - ind (3): `[eta, etaCtor id, etaParams, etaFields, unitlike, unitParams]` (the caps CoreC reads);
  - rec (5): `[majorIdx, rulePrefix, nRules]`, then `nRules` rules of 11 words each:
    `[ctor id, nfields, ctorParams, fire (0 inert, 1 plain, 2 nested), k, eta, compareParams, rhs node,
    lvls level-list node, nPins, pins offset]`; a nested rule's pin nodes are at `cb[pins offset + j]`;
  - proj table (6): `[numParams, ctor id, numFields, structSort level node, off, structName id, nBodies, nGuards,
    body nodes …, guard level nodes …]`;
  - axiom (0), thm (2): none.
* `c40` = `constValAtM` (kind 1, the value node). `c41` = `ruleRhsAtM`: kind 5, `r41` finds the FIRST rule whose
  ctor id is `j` (= `rules.find?`, ids being injective), then its rhs.
* `pt` is indexed by STRUCTURE name id `T`: the record of the constant `projTableName T` (0 = none). `p42` =
  `findProj? T i` (the record, when `i < numFields`), `t44` = `towerSlotsAllF` (1/0, O(1)), `n43` = `natOpStoredF`
  (1/0). The two literal guards (`natLitSupportedF`, `strLitSupportedF`) are environment-level words (spec: `GRel`).
  `recSlotsAllF` and `andRescueSlotsF` are M3d's (they need `projFnName` ids and level `isEquiv`).
* Spines: `h45` = node of `getAppFn` (`U` only when the spine is longer than the fuel), `a45` pushes the argument
  nodes outermost FIRST (`getAppArgs` reversed). `d46` = the record of the head constant (`U` give-up, 0 = the head
  is not a constant or not found). Then StateC's head helpers, each 1/0 or `U`: `i46` = `isCtorAppC`, `k46` =
  `headHintC`'s code (the height is `g40 cb o 2` at `d46`'s record), `u46` = `unfoldableHeadC`, `e46` =
  `etaCtorShapeC`. -/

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

def i39 (cb : Buf) (o : UInt64) (s ht : Buf) (na e l x : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let m := bget cb (o + 2);
  if m < 4294967296 then
    (let ub := u38 4294967296 s l m bnew;
    let kb := k38 4294967296 cb (o + 3) (bsize ub) bnew;
    x37 kb ub s ht na e x)
  else (s, ht, na, 18446744073709551615)

def g40 (cb : Buf) (o k : UInt64) : UInt64 := bget cb (o + 4 + bget cb (o + 2) + k)

def c39 (et cb : Buf) (vb : UInt64) (s ht : Buf) (na e i l : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let o := f38 et cb vb i;
  if o == 0 then (s, ht, na, 18446744073709551615)
  else i39 cb o s ht na e l (bget cb (o + 3 + bget cb (o + 2)))

def c40 (et cb : Buf) (vb : UInt64) (s ht : Buf) (na e i l : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let o := f38 et cb vb i;
  if o == 0 then (s, ht, na, 18446744073709551615)
  else if bget cb o == 1 then i39 cb o s ht na e l (g40 cb o 0)
  else (s, ht, na, 18446744073709551615)

def r41 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, cb, q, c, j => 0
  | n + 1, cb, q, c, j => if c == 0 then 0 else if bget cb q == j then q else r41 n cb (q + 11) (c - 1) j

def c41 (et cb : Buf) (vb : UInt64) (s ht : Buf) (na e i j l : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let o := f38 et cb vb i;
  if o == 0 then (s, ht, na, 18446744073709551615)
  else if bget cb o == 5 then
    (let c := g40 cb o 2;
    if c < 4294967296 then
      (let q := r41 4294967296 cb (o + 7 + bget cb (o + 2)) c j;
      if q == 0 then (s, ht, na, 18446744073709551615)
      else i39 cb o s ht na e l (bget cb (q + 7)))
    else (s, ht, na, 18446744073709551615))
  else (s, ht, na, 18446744073709551615)
def n43 (et cb : Buf) (vb i : UInt64) : UInt64 :=
  let o := f38 et cb vb i;
  if o == 0 then 0 else if bget cb o == 1 then 1 else 0

def p42 (pt cb : Buf) (vb t i : UInt64) : UInt64 :=
  let o := f38 pt cb vb t;
  if o == 0 then 0 else if i < g40 cb o 2 then o else 0

def t44 (pt cb : Buf) (vb t nf : UInt64) : UInt64 :=
  if nf == 0 then 1
  else
    (let o := f38 pt cb vb t;
    if o == 0 then 0 else if g40 cb o 2 < nf then 0 else 1)
def h45 : Nat → Buf → UInt64 → UInt64
  | 0, s, x => 18446744073709551615
  | n + 1, s, x => if bget s (3 * x) == 11 then h45 n s (bget s (3 * x + 1)) else x

def a45 : Nat → Buf → UInt64 → Buf → Buf
  | 0, s, x, ab => ab
  | n + 1, s, x, ab => if bget s (3 * x) == 11 then a45 n s (bget s (3 * x + 1)) (bpush ab (bget s (3 * x + 2))) else ab

def d46 (et cb : Buf) (vb : UInt64) (s : Buf) (x : UInt64) : UInt64 :=
  let h := h45 4294967296 s x;
  if h == 18446744073709551615 then 18446744073709551615
  else if bget s (3 * h) == 8 then f38 et cb vb (bget s (3 * h + 1))
  else 0

def i46 (et cb : Buf) (vb : UInt64) (s : Buf) (x : UInt64) : UInt64 :=
  let o := d46 et cb vb s x;
  if o == 18446744073709551615 then 18446744073709551615
  else if o == 0 then 0
  else if bget cb o == 4 then 1
  else 0

def k46 (et cb : Buf) (vb : UInt64) (s : Buf) (x : UInt64) : UInt64 :=
  let o := d46 et cb vb s x;
  if o == 18446744073709551615 then 18446744073709551615
  else if o == 0 then 0
  else if bget cb o == 1 then g40 cb o 1
  else 0

def u46 (et cb : Buf) (vb : UInt64) (s : Buf) (x : UInt64) : UInt64 :=
  let o := d46 et cb vb s x;
  if o == 18446744073709551615 then 18446744073709551615
  else if o == 0 then 0
  else if bget cb o == 1 then
    (let m := bget cb (o + 2);
    if m < 4294967295 then
      (let h := h45 4294967296 s x;
      if bsize (u38 4294967296 s (bget s (3 * h + 2)) 4294967295 bnew) == m then 1 else 0)
    else 18446744073709551615)
  else 0

def e46 (et cb : Buf) (vb : UInt64) (s : Buf) (x : UInt64) : UInt64 :=
  let o := d46 et cb vb s x;
  if o == 18446744073709551615 then 18446744073709551615
  else if o == 0 then 0
  else if bget cb o == 4 then
    (let np := g40 cb o 0;
    let nf := g40 cb o 1;
    if np < 4294967296 then
      (if nf < 4294967296 then (if bsize (a45 4294967296 s x bnew) == np + nf then 1 else 0)
      else 18446744073709551615)
    else 18446744073709551615)
  else 0
-- nk:end
