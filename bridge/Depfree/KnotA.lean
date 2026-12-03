import Depfree.KnotB

/-! DEPFREE M3c pilot (A): the same slice as `k48` (KnotB.lean), as an explicit-stack machine in TODAY's subset
(tail calls only). Each (B) nested call `k48 n OPK P (k48 n OP Q a)` becomes a PUSH of the frame `[OPK, P…]`
and a call of `OP Q`; a value return pops the top frame and calls its op with the value as the tuple's subject.

Stack `k`: append-only 9-word frames `[op, l, f, d, x, y, z, w, parent]`, the top frame at words `t-1 … t+7`
(`t = 0`: empty). Mode `m`: 0 = call `op …`, 1 = return the tuple's `v` to the top frame. Ops as in `k48`. -/

set_option linter.unusedVariables false

-- nk:begin
def f49 (k : Buf) (op l f d x y z w t : UInt64) : Buf :=
  bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush k op) l) f) d) x) y) z) w) t

def k49 : Nat → Buf → Buf → UInt64 → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → Buf × Buf × Buf × UInt64 × UInt64 → Buf × Buf × Buf × UInt64 × UInt64
  | 0, et, cb, vb, c, k, t, m, op, l, f, d, x, y, z, w, a =>
    (let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    (mt, s, ht, na, 18446744073709551615))
  | n + 1, et, cb, vb, c, k, t, m, op, l, f, d, x, y, z, w, a =>
    let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (mt, s, ht, na, v)
    else if m == 1 then
      (if t == 0 then (mt, s, ht, na, v)
      else k49 n et cb vb c k (bget k (t + 7)) 0 (bget k (t - 1)) (bget k t) (bget k (t + 1)) (bget k (t + 2))
        (bget k (t + 3)) (bget k (t + 4)) (bget k (t + 5)) (bget k (t + 6)) a)
    else if op == 0 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt 0 x 0 (h31 c 0 x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          k49 n et cb vb c (f49 k 8 0 0 0 0 x 0 0 t) (bsize k + 1) 0 1 (l - 1) 4611686018427387904 d 0 0 0 0
            (mt, s, ht, na, x)
        else k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 1 then
      (if f == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let tg := bget s (3 * v);
        if tg == 7 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 6 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 13 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 12 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 8 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 17 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
        else if tg == 11 then
          (let h := h45 4294967296 s v;
          let q := n47 4294967296 s v 0;
          if h == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if q == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else k49 n et cb vb c (f49 k 2 l (f - 1) d v q 0 0 t) (bsize k + 1) 0 0 l 0 d h 0 0 0 a)
        else (mt, s, ht, na, 18446744073709551615)))
    else if op == 2 then
      (if y == 0 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
      else
        (let g := g47 4294967296 s x (y - 1);
        if g == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget s (3 * v) == 12 then
          (let q := bget s (3 * v + 2);
          if bget s (3 * bget s (3 * q + 2)) == 20 then
            k49 n et cb vb c k t 0 3 l f d (bget s (3 * q + 1)) x y (y - 1) a
          else (mt, s, ht, na, 18446744073709551615))
        else
          (let o := d46 et cb vb s v;
          if o == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if o == 0 then k49 n et cb vb c k t 0 2 l f d x (y - 1) 0 0 (mt, m32 s ht na c 11 v (bget s (3 * g + 2)))
          else if bget cb o == 5 then (mt, s, ht, na, 18446744073709551615)
          else k49 n et cb vb c k t 0 2 l f d x (y - 1) 0 0 (mt, m32 s ht na c 11 v (bget s (3 * g + 2))))))
    else if op == 3 then
      (if w == 0 then
        (let r := x34 (v47 4294967296 s y w z bnew) s ht na c 5 0 (z - w) x 0;
        k49 n et cb vb c k t 0 1 l f d 0 0 0 0 (mt, r))
      else
        (let g := g47 4294967296 s y (w - 1);
        if g == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget s (3 * x) == 12 then
          (let q := bget s (3 * x + 2);
          if bget s (3 * bget s (3 * q + 2)) == 20 then k49 n et cb vb c k t 0 3 l f d (bget s (3 * q + 1)) y z (w - 1) a
          else (mt, s, ht, na, 18446744073709551615))
        else
          (let r := x34 (v47 4294967296 s y w z bnew) s ht na c 5 0 (z - w) x 0;
          k49 n et cb vb c (f49 k 2 l f d y w 0 0 t) (bsize k + 1) 0 1 l f d 0 0 0 0 (mt, r))))
    else if op == 4 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt 1 x 0 (h31 c 1 x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          k49 n et cb vb c (f49 k 8 0 0 0 1 x 0 0 t) (bsize k + 1) 0 5 (l - 1) 4611686018427387904 d 0 0 0 0
            (mt, s, ht, na, x)
        else k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 5 then
      (if f == 0 then (mt, s, ht, na, 18446744073709551615)
      else k49 n et cb vb c (f49 k 6 l f d 0 0 0 0 t) (bsize k + 1) 0 0 l 0 d v 0 0 0 a)
    else if op == 6 then
      (let f1 := bget s (3 * v + 1);
      if bget s (3 * v) == 11 then
        (if bget s (3 * f1) == 8 then
          (if bget s (3 * bget s (3 * f1 + 2)) == 9 then (mt, s, ht, na, 18446744073709551615)
          else k49 n et cb vb c k t 0 10 l f d 0 0 0 0 a)
        else if bget s (3 * f1) == 11 then
          (let f2 := bget s (3 * f1 + 1);
          if bget s (3 * f2) == 8 then
            (if bget s (3 * bget s (3 * f2 + 2)) == 9 then (mt, s, ht, na, 18446744073709551615)
            else k49 n et cb vb c k t 0 10 l f d 0 0 0 0 a)
          else k49 n et cb vb c k t 0 10 l f d 0 0 0 0 a)
        else k49 n et cb vb c k t 0 10 l f d 0 0 0 0 a)
      else k49 n et cb vb c k t 0 10 l f d 0 0 0 0 a)
    else if op == 10 then
      (let o := d46 et cb vb s v;
      if o == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
      else if o == 0 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a
      else if bget cb o == 1 then
        (let h := h45 4294967296 s v;
        let ln := l47 4294967296 s (bget s (3 * h + 2)) 0;
        if ln == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if ln == bget cb (o + 2) then
          (let r := c40 et cb vb s ht na c (bget s (3 * h + 1)) (bget s (3 * h + 2));
          let q := n47 4294967296 s v 0;
          if q == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else k49 n et cb vb c k t 0 5 l (f - 1) d 0 0 0 0 (mt, b47 4294967296 r c v q))
        else k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a)
      else k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 a)
    else if op == 7 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt 2 x 0 (h31 c 2 x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          (let tg := bget s (3 * x);
          if tg == 7 then
            k49 n et cb vb c (f49 k 8 0 0 0 2 x 0 0 t) (bsize k + 1) 0 9 0 0 0 0 0 0 0
              (mt, m32 s ht na c 1 (bget s (3 * x + 1)) 0)
          else if tg == 6 then
            (if bget s (3 * x + 1) < d then k49 n et cb vb c k t 0 8 0 0 0 2 x 0 0 (mt, s, ht, na, bget s (3 * x + 2))
            else (mt, s, ht, na, 18446744073709551615))
          else if tg == 8 then
            (let o := f38 et cb vb (bget s (3 * x + 1));
            if o == 0 then (mt, s, ht, na, 18446744073709551615)
            else if bget cb o == 6 then (mt, s, ht, na, 18446744073709551615)
            else if l47 4294967296 s (bget s (3 * x + 2)) 0 == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
            else if l47 4294967296 s (bget s (3 * x + 2)) 0 == bget cb (o + 2) then
              k49 n et cb vb c k t 0 8 0 0 0 2 x 0 0 (mt, c39 et cb vb s ht na c (bget s (3 * x + 1)) (bget s (3 * x + 2)))
            else (mt, s, ht, na, 18446744073709551615))
          else (mt, s, ht, na, 18446744073709551615))
        else k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 8 then
      (let j := y31 4294967296 mt x y 0 (h31 c x y 0);
      if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
      else if bget mt (4 * j) == 0 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 (w31 mt j x y 0 v, s, ht, na, v)
      else (mt, s, ht, na, 18446744073709551615))
    else if op == 9 then k49 n et cb vb c k t 1 0 0 0 0 0 0 0 0 (mt, m32 s ht na c 7 v 0)
    else (mt, s, ht, na, 18446744073709551615)
-- nk:end
