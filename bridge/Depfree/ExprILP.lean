import Depfree.ExprArenaPf

/-! DEPFREE M2, slice 3: `Expr.instantiateLevelParams ks us` in nk.

* `y23`/`q23`: `Level.substPW ks us pw` on a PropWhen node. A `never` node is returned as is; a name list is
  walked, each name looked up in `kb` (the ids of `ks`, first match, `y3`); a found name is replaced by the
  zero-ness of `us[j]` (a level scan with an explicit stack of 2-word frames `[node, parent]`: `succ` gives
  `never`, `max` scans both sides, `imax` its right side, `param` contributes its name), an unfound name is kept.
  The result list is built by prepending (`[21, id, acc]`); order and duplicates are immaterial, since
  `inter (ifAllZero ps) (ifAllZero qs) = ifAllZero (ps ++ qs)` and `ifAllZero` depends only on membership.
* `x24`/`x25`: the rebuild of an expression, its levels and level lists, with `param` leaves substituted
  (`ub[j]` for the first `j` with `kb[j] = id`) and every binder's PropWhen through `q23`. 5-word frames
  `[kind, T, A, B, parent]`: 0 unary `[T, v, A]`, 1 unary `[T, A, v]`, 2/3 binary, 4/5 binder, 6/7/8 `letE`.

Both return the arena with a TRAILER node `[23, result, node count]` appended (no tuple results, so no
destructuring in the callers); result `U` on fuel exhaustion or a 2^40 guard. -/

set_option linter.unusedVariables false

-- nk:begin
def y23 : Nat → Buf → Buf → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf
  | 0, kb, ub, s, na, k, z, m, h, l, acc => a20 s 23 18446744073709551615 18446744073709551615
  | n + 1, kb, ub, s, na, k, z, m, h, l, acc =>
    if na < 1099511627776 then
      (if m == 0 then
        (let t := bget s (3 * h);
        if t == 22 then a20 s 23 acc (na + 1)
        else if t == 21 then
          (let j := y3 4294967296 kb (bget s (3 * h + 1)) 0;
          if j == 18446744073709551615 then a20 s 23 18446744073709551615 18446744073709551615
          else if j < bsize kb then y23 n kb ub s na k 0 1 (bget s (3 * h + 2)) (bget ub j) acc
          else y23 n kb ub (a20 s 21 (bget s (3 * h + 1)) acc) (na + 1) k z 0 (bget s (3 * h + 2)) l na)
        else a20 s 23 18446744073709551615 18446744073709551615)
      else
        (let t := bget s (3 * l);
        if t == 1 then a20 (a20 s 20 0 0) 23 na (na + 2)
        else if t == 2 then
          y23 n kb ub s na (bpush (bpush k (bget s (3 * l + 2))) z) (bsize k + 1) 1 h (bget s (3 * l + 1)) acc
        else if t == 3 then y23 n kb ub s na k z 1 h (bget s (3 * l + 2)) acc
        else if t == 0 then
          (if z == 0 then y23 n kb ub s na k z 0 h l acc
          else y23 n kb ub s na k (bget k z) 1 h (bget k (z - 1)) acc)
        else if t == 4 then
          (if z == 0 then y23 n kb ub (a20 s 21 (bget s (3 * l + 1)) acc) (na + 1) k z 0 h l na
          else y23 n kb ub (a20 s 21 (bget s (3 * l + 1)) acc) (na + 1) k (bget k z) 1 h (bget k (z - 1)) na)
        else a20 s 23 18446744073709551615 18446744073709551615))
    else a20 s 23 18446744073709551615 18446744073709551615

def q23 (kb ub s : Buf) (na h : UInt64) : Buf :=
  if bget s (3 * h) == 20 then (if na < 1099511627776 then a20 s 23 h (na + 1)
    else a20 s 23 18446744073709551615 18446744073709551615)
  else if na < 1099511627776 then y23 4294967296 kb ub (a20 s 22 0 0) (na + 1) bnew 0 0 h 0 na
  else a20 s 23 18446744073709551615 18446744073709551615

def f24 (k : Buf) (h t a b z : UInt64) : Buf := bpush (bpush (bpush (bpush (bpush k h) t) a) b) z

def x24 : Nat → Buf → Buf → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf
  | 0, kb, ub, s, na, k, z, m, x, v => a20 s 23 18446744073709551615 18446744073709551615
  | n + 1, kb, ub, s, na, k, z, m, x, v =>
    if na < 1099511627776 then
      (if m == 0 then
        (let t := bget s (3 * x);
        if t == 4 then
          (let j := y3 4294967296 kb (bget s (3 * x + 1)) 0;
          if j == 18446744073709551615 then a20 s 23 18446744073709551615 18446744073709551615
          else if j < bsize kb then x24 n kb ub s na k z 1 x (bget ub j)
          else x24 n kb ub s na k z 1 x x)
        else if t == 1 then x24 n kb ub s na (f24 k 0 1 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 7 then x24 n kb ub s na (f24 k 0 7 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 18 then
          x24 n kb ub s na (f24 k 0 18 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 6 then
          x24 n kb ub s na (f24 k 1 6 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2)) v
        else if t == 8 then
          x24 n kb ub s na (f24 k 1 8 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2)) v
        else if t == 2 then
          x24 n kb ub s na (f24 k 2 2 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 3 then
          x24 n kb ub s na (f24 k 2 3 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 10 then
          x24 n kb ub s na (f24 k 2 10 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 11 then
          x24 n kb ub s na (f24 k 2 11 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 12 then
          x24 n kb ub s na (f24 k 4 12 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 13 then
          x24 n kb ub s na (f24 k 4 13 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 14 then
          x24 n kb ub s na (f24 k 6 14 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else x24 n kb ub s na k z 1 x x)
      else if z == 0 then a20 s 23 v (na + 1)
      else
        (let h := bget k (z - 1);
        let t := bget k z;
        let a := bget k (z + 1);
        let r := bget k (z + 3);
        if h == 0 then x24 n kb ub (a20 s t v a) (na + 1) k r 1 x na
        else if h == 1 then x24 n kb ub (a20 s t a v) (na + 1) k r 1 x na
        else if h == 2 then x24 n kb ub s na (f24 k 3 t v 0 r) (bsize k + 1) 0 a v
        else if h == 3 then x24 n kb ub (a20 s t a v) (na + 1) k r 1 x na
        else if h == 4 then x24 n kb ub s na (f24 k 5 t v a r) (bsize k + 1) 0 (bget s (3 * a + 1)) v
        else if h == 5 then
          (let b := bget k (z + 2);
          let s1 := q23 kb ub s na (bget s (3 * b + 2));
          let p := bget s1 (bsize s1 - 2);
          let na1 := bget s1 (bsize s1 - 1);
          if p == 18446744073709551615 then a20 s 23 18446744073709551615 18446744073709551615
          else if na1 < 1099511627776 then x24 n kb ub (a20 (a20 s1 15 v p) t a na1) (na1 + 2) k r 1 x (na1 + 1)
          else a20 s 23 18446744073709551615 18446744073709551615)
        else if h == 6 then x24 n kb ub s na (f24 k 7 v a 0 r) (bsize k + 1) 0 (bget s (3 * a + 1)) v
        else if h == 7 then x24 n kb ub s na (f24 k 8 t v (bget s (3 * a + 2)) r) (bsize k + 1) 0 (bget s (3 * a + 2)) v
        else if h == 8 then x24 n kb ub (a20 (a20 s 16 a v) 14 t na) (na + 2) k r 1 x (na + 1)
        else a20 s 23 18446744073709551615 18446744073709551615))
    else a20 s 23 18446744073709551615 18446744073709551615

def x25 (kb ub s : Buf) (na x : UInt64) : Buf := x24 4294967296 kb ub s na bnew 0 0 x 0
-- nk:end
