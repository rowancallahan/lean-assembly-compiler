import Depfree.LevelEquiv
import ConLeche.Kernel.ExprOps

/-! DEPFREE M2, slice 1: con-leche expressions in the SAME 3-word arena as the levels, and one generic
depth-indexed rebuild machine `x20`.

Arena: node `k` = words `3k, 3k+1, 3k+2`. Level nodes keep M1's tags 0–4 (so every M1 lemma applies to a mixed
arena unchanged); expression nodes use tags ≥ 5. Three-field nodes go through a helper node.
* 5 `bvar i`          `[5, i, 0]`
* 6 `fvar idx ty`     `[6, idx, ty]`
* 7 `sort u`          `[7, u, 0]`              (u a level node)
* 8 `const n us`      `[8, nameId, ls]`        (ls a level-list node: 9 nil `[9,0,0]`, 10 cons `[10, u, tail]`)
* 11 `app f a`        `[11, f, a]`
* 12 `lam ty b m`     `[12, ty, q]`, q = `[15, b, pw]` (pw a PropWhen node, see `PwAt`)
* 13 `forallE ty b m` `[13, ty, q]`, q = `[15, b, pw]`
* 14 `letE ty v b`    `[14, ty, q]`, q = `[16, v, b]`
* 17 `lit l`          `[17, litId, 0]`
* 18 `proj s i e`     `[18, e, q]`, q = `[19, nameId, i]`
* PropWhen: 20 `never`; 21 `[21, nameId, tail]` / 22 `[22,0,0]` a name list `ns`, meaning `ifAllZero ns`.
Children (and helper nodes) are always at smaller indices.

`x20` rebuilds node `x` under op `o` (params `p1`, `p2`) at depth `c`, appending new nodes to the arena:
* o 0 `instantiate1 · v d` (p1 = v);           o 1 `liftLooseBVars n c` (p1 = n);
* o 2 `instantiate1Lift · v d` (p1 = v);       o 3 `abstract1 · d k` (p1 = d);
* o 4 `abstractRange · d k c` (p1 = d, p2 = k); o 5 `instantiateList · vs d` (vs = the first p2 nodes of `vb`).
Explicit stack of 9-word frames `[kind, o, p1, p2, n1, c, n2, n3, parent]` (frame at word `z - 1`, `z = 0` empty).
Result `(arena, node count, node)`, node `U` on fuel exhaustion or a 2^40 guard. -/

set_option linter.unusedVariables false

-- nk:begin
def a20 (s : Buf) (t x y : UInt64) : Buf := bpush (bpush (bpush s t) x) y

def f20 (k : Buf) (h o p q n c u r z : UInt64) : Buf :=
  bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush k h) o) p) q) n) c) u) r) z

def g20 (i c p q : UInt64) : UInt64 :=
  if i < 1099511627776 then (if c < 1099511627776 then (if p < 1099511627776 then
    (if q < 1099511627776 then 1 else 0) else 0) else 0) else 0

def x20 : Nat → Buf → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → Buf × UInt64 × UInt64
  | 0, vb, s, na, k, z, m, o, p, q, x, c, v => (s, na, 18446744073709551615)
  | n + 1, vb, s, na, k, z, m, o, p, q, x, c, v =>
    if m == 0 then
      (let t := bget s (3 * x);
      if t == 5 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 0 then
            (if i == c then x20 n vb s na k z 1 o p q x c p
            else if c < i then
              (if na < 1099511627776 then x20 n vb (a20 s 5 (i - 1) 0) (na + 1) k z 1 o p q x c na
              else (s, na, 18446744073709551615))
            else x20 n vb s na k z 1 o p q x c x)
          else if o == 1 then
            (if i < c then x20 n vb s na k z 1 o p q x c x
            else if na < 1099511627776 then x20 n vb (a20 s 5 (i + p) 0) (na + 1) k z 1 o p q x c na
            else (s, na, 18446744073709551615))
          else if o == 2 then
            (if i == c then x20 n vb s na k z 0 1 c 0 p 0 v
            else if c < i then
              (if na < 1099511627776 then x20 n vb (a20 s 5 (i - 1) 0) (na + 1) k z 1 o p q x c na
              else (s, na, 18446744073709551615))
            else x20 n vb s na k z 1 o p q x c x)
          else if o == 5 then
            (if i < c then x20 n vb s na k z 1 o p q x c x
            else if i - c < q then x20 n vb s na k z 0 5 0 (i - c) (bget vb (i - c)) c v
            else if na < 1099511627776 then x20 n vb (a20 s 5 (i - q) 0) (na + 1) k z 1 o p q x c na
            else (s, na, 18446744073709551615))
          else x20 n vb s na k z 1 o p q x c x)
        else (s, na, 18446744073709551615))
      else if t == 6 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 3 then
            (if i == p then
              (if na < 1099511627776 then x20 n vb (a20 s 5 c 0) (na + 1) k z 1 o p q x c na
              else (s, na, 18446744073709551615))
            else x20 n vb s na k z 1 o p q x c x)
          else if o == 4 then
            (if i < p then x20 n vb s na k z 1 o p q x c x
            else if i < p + q then
              (if na < 1099511627776 then x20 n vb (a20 s 5 (c + (p + q - 1 - i)) 0) (na + 1) k z 1 o p q x c na
              else (s, na, 18446744073709551615))
            else x20 n vb s na k z 1 o p q x c x)
          else x20 n vb s na k z 1 o p q x c x)
        else (s, na, 18446744073709551615))
      else if t == 11 then
        x20 n vb s na (f20 k 0 o p q (bget s (3 * x + 2)) c 0 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c v
      else if t == 12 then
        (let h := bget s (3 * x + 2);
        x20 n vb s na (f20 k 2 o p q (bget s (3 * h + 1)) c 12 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 13 then
        (let h := bget s (3 * x + 2);
        x20 n vb s na (f20 k 2 o p q (bget s (3 * h + 1)) c 13 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 14 then
        (let h := bget s (3 * x + 2);
        x20 n vb s na (f20 k 4 o p q (bget s (3 * h + 1)) c (bget s (3 * h + 2)) 0 z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 18 then
        x20 n vb s na (f20 k 7 0 0 0 0 0 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c v
      else x20 n vb s na k z 1 o p q x c x)
    else if z == 0 then (s, na, v)
    else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 0 then
        x20 n vb s na (f20 k 1 0 0 0 0 0 v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2))
          (bget k (z + 3)) (bget k (z + 4)) v
      else if h == 1 then
        (if na < 1099511627776 then x20 n vb (a20 s 11 (bget k (z + 5)) v) (na + 1) k r 1 o p q x c na
        else (s, na, 18446744073709551615))
      else if h == 2 then
        (if bget k (z + 4) < 1099511627776 then
          x20 n vb s na (f20 k 3 0 0 0 v 0 (bget k (z + 5)) (bget k (z + 6)) r) (bsize k + 1) 0 (bget k z)
            (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1) v
        else (s, na, 18446744073709551615))
      else if h == 3 then
        (if na < 1099511627776 then
          x20 n vb (a20 (a20 s 15 v (bget k (z + 6))) (bget k (z + 5)) (bget k (z + 3)) na) (na + 2) k r 1 o p q x c
            (na + 1)
        else (s, na, 18446744073709551615))
      else if h == 4 then
        x20 n vb s na (f20 k 5 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 5)) (bget k (z + 4)) v 0 r)
          (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4)) v
      else if h == 5 then
        (if bget k (z + 4) < 1099511627776 then
          x20 n vb s na (f20 k 6 0 0 0 0 0 (bget k (z + 5)) v r) (bsize k + 1) 0 (bget k z)
            (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1) v
        else (s, na, 18446744073709551615))
      else if h == 6 then
        (if na < 1099511627776 then
          x20 n vb (a20 (a20 s 16 (bget k (z + 6)) v) 14 (bget k (z + 5)) na) (na + 2) k r 1 o p q x c (na + 1)
        else (s, na, 18446744073709551615))
      else if h == 7 then
        (if na < 1099511627776 then x20 n vb (a20 s 18 v (bget k (z + 5))) (na + 1) k r 1 o p q x c na
        else (s, na, 18446744073709551615))
      else (s, na, 18446744073709551615))

def x21 (vb s : Buf) (na o p q x c : UInt64) : Buf × UInt64 × UInt64 :=
  x20 4294967296 vb s na bnew 0 0 o p q x c 0
-- nk:end
