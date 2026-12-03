import Depfree.Mk

/-! DEPFREE M3a, step 4: `x33`, the port of `x20` (ExprArena.lean) to the interning constructor `m32`. Same
machine, same frames, same ops; every node it builds goes through `m32` (table `ht`, `e` home slots), so the
arena stays hash-consed. A build that gives up (`m32` returns `U`: table overflow or the 2^40 node guard) ends
the run with `U`. `x34` is the entry point (as `x21`).

The arena state travels as ONE tuple argument `(arena, table, count, value)`, and a build passes `m32`'s result
straight into the recursive call; the next iteration destructures it and stops on `U`. (A `let (…) := m32 …` match
inside the recursive body makes Lean's equation lemmas evaluate `m32`'s literal-fuel probe: out of memory.) A
binder or `let` node needs two builds: mode `m = 2` builds the outer node from the helper just interned, then pops
the frame. -/

set_option linter.unusedVariables false

-- nk:begin
def x33 : Nat → Buf → Buf × Buf × UInt64 × UInt64 → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → Buf × Buf × UInt64 × UInt64
  | 0, vb, a, e, k, z, m, o, p, q, x, c =>
    (let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2; (s, ht, na, 18446744073709551615))
  | n + 1, vb, a, e, k, z, m, o, p, q, x, c =>
    let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (s, ht, na, 18446744073709551615)
    else if m == 0 then
      (let t := bget s (3 * x);
      if t == 5 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 0 then
            (if i == c then x33 n vb (s, ht, na, p) e k z 1 o p q x c
            else if c < i then
              x33 n vb (m32 s ht na e 5 (i - 1) 0) e k z 1 o p q x c
            else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
          else if o == 1 then
            (if i < c then x33 n vb (s, ht, na, x) e k z 1 o p q x c
            else x33 n vb (m32 s ht na e 5 (i + p) 0) e k z 1 o p q x c)
          else if o == 2 then
            (if i == c then x33 n vb (s, ht, na, v) e k z 0 1 c 0 p 0
            else if c < i then
              x33 n vb (m32 s ht na e 5 (i - 1) 0) e k z 1 o p q x c
            else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
          else if o == 5 then
            (if i < c then x33 n vb (s, ht, na, x) e k z 1 o p q x c
            else if i - c < q then x33 n vb (s, ht, na, v) e k z 0 5 0 (i - c) (bget vb (i - c)) c
            else x33 n vb (m32 s ht na e 5 (i - q) 0) e k z 1 o p q x c)
          else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
        else (s, ht, na, 18446744073709551615))
      else if t == 6 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 3 then
            (if i == p then
              x33 n vb (m32 s ht na e 5 c 0) e k z 1 o p q x c
            else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
          else if o == 4 then
            (if i < p then x33 n vb (s, ht, na, x) e k z 1 o p q x c
            else if i < p + q then
              x33 n vb (m32 s ht na e 5 (c + (p + q - 1 - i)) 0) e k z 1 o p q x c
            else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
          else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
        else (s, ht, na, 18446744073709551615))
      else if t == 11 then
        x33 n vb (s, ht, na, v) e (f20 k 0 o p q (bget s (3 * x + 2)) c 0 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c
      else if t == 12 then
        (let h := bget s (3 * x + 2);
        x33 n vb (s, ht, na, v) e (f20 k 2 o p q (bget s (3 * h + 1)) c 12 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 13 then
        (let h := bget s (3 * x + 2);
        x33 n vb (s, ht, na, v) e (f20 k 2 o p q (bget s (3 * h + 1)) c 13 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 14 then
        (let h := bget s (3 * x + 2);
        x33 n vb (s, ht, na, v) e (f20 k 4 o p q (bget s (3 * h + 1)) c (bget s (3 * h + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 18 then
        x33 n vb (s, ht, na, v) e (f20 k 7 0 0 0 0 0 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c
      else x33 n vb (s, ht, na, x) e k z 1 o p q x c)
    else if m == 1 then
      (if z == 0 then (s, ht, na, v)
      else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 0 then
        x33 n vb (s, ht, na, v) e (f20 k 1 0 0 0 0 0 v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4))
      else if h == 1 then
        x33 n vb (m32 s ht na e 11 (bget k (z + 5)) v) e k r 1 o p q x c
      else if h == 2 then
        (if bget k (z + 4) < 1099511627776 then
          x33 n vb (s, ht, na, v) e (f20 k 3 0 0 0 v 0 (bget k (z + 5)) (bget k (z + 6)) r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1)
        else (s, ht, na, 18446744073709551615))
      else if h == 3 then
        x33 n vb (m32 s ht na e 15 v (bget k (z + 6))) e k z 2 o p q x c
      else if h == 4 then
        x33 n vb (s, ht, na, v) e (f20 k 5 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 5)) (bget k (z + 4)) v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4))
      else if h == 5 then
        (if bget k (z + 4) < 1099511627776 then
          x33 n vb (s, ht, na, v) e (f20 k 6 0 0 0 0 0 (bget k (z + 5)) v r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1)
        else (s, ht, na, 18446744073709551615))
      else if h == 6 then
        x33 n vb (m32 s ht na e 16 (bget k (z + 6)) v) e k z 2 o p q x c
      else if h == 7 then
        x33 n vb (m32 s ht na e 18 v (bget k (z + 5))) e k r 1 o p q x c
      else (s, ht, na, 18446744073709551615)))
    else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 3 then x33 n vb (m32 s ht na e (bget k (z + 5)) (bget k (z + 3)) v) e k r 1 o p q x c
      else if h == 6 then x33 n vb (m32 s ht na e 14 (bget k (z + 5)) v) e k r 1 o p q x c
      else (s, ht, na, 18446744073709551615))

def x34 (vb s ht : Buf) (na e o p q x c : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  x33 4294967296 vb (s, ht, na, 0) e bnew 0 0 o p q x c
-- nk:end
