import Depfree.EnvTab

/-! DEPFREE M3c pilot (B): the knot as ONE self-recursive def on fuel (the G5 form), on the pilot slice.

`k48 n et cb vb pt lk gw c op q L f d x y z w a` dispatches on the op word. `q` is the `cheap` flag of the whnfCore
family (ops 0–3, 1 = cheap, else 0; the other ops ignore it), `pt` the projection table (M3b `p42`), `lk` the
literal kinds by lit id (0 nat, 1 str), `gw` the global words `[natLit, strLit, Nat name id or U, String name id or U]`. The fuel `n` only bounds nk's own recursion: every
con-leche counter (the knot level `L`, the loop budgets `f`) is DATA, so nk gives up (`U`) exactly where
con-leche throws, and on its own fuel running out. A knot call `r.op …` of con-leche is a self-call `k48 n …`;
the code after it is a CONTINUATION op whose state input is that self-call (`k48 n OPK … (k48 n OP … a)`),
so no stack is needed.

State tuple `a = (mt, s, ht, na, v)`: memo table (HTab layout, keys `(κ, node, 0)`: κ 0 `whnfCoreC`, 1 `whnfC`,
2 `inferC`, 3 `whnfCoreCheapC`), arena, interning table, node count, value. Every op first propagates `v = U`.

Ops (`e` = the expression at node `x`, "subject" = the tuple's `v`):
* 0 WCORE  `(coreKnotI fe L).whnfCore cheap d e`: memo κ `3q`; miss: LOOP at level `L-1`, budget `2^62`, then 8.
* 1 LOOP   `whnfCoreLoopI (coreKnotI fe L) fe cheap d f subject`: atoms return; `app`: WCORE of the head
           (level `L`), then APP with `k` = LOOP at `f-1`; `proj`: WHNF (or cheap WCORE) of the scrutinee, then 11.
* 2 APP    `whnfAppI … d k subject rest` (k = LOOP at `f`), `rest` = the last `y` args of the spine `x`.
           lam head under `betaSkip` → PEEL; other lam → U (pilot); ι possible (head a recursor) → U (pilot).
* 3 PEEL   `betaPeelI … d k t acc rest`, `t` = node `x`, spine `y`, `acc` = spine args at depths `w … z-1`,
           `rest` = the last `w` args.
* 4 WHNF   `(coreKnotI fe L).whnf d e`: memo κ 1; miss: WLOOP at level `L-1`, budget `2^62`, then 8.
* 5 WLOOP  `whnfLoopI (coreKnotI fe L) fe d f subject`: WCORE (level `L`) then 6.
* 6 WSTEP  rest of `whnfStepI` on `e₁` = subject: `reduceNatI` (U if it could fire, pilot), delta via `c40`
           and the spine rebuild `b47`, then WLOOP at `f-1`.
* 7 INFER  `(coreKnotI fe L).infer d e`: memo κ 2; `sort`, `fvar`, `const` (via `c39`), `lit` (kind `g = lk[id]`: if
           `gw[g] = 1`, `const gw[g+2] []` built as `m32 … 9 0 0` then `m32 … 8 id lnil`; else U); else U (pilot).
* 8 MEMO   insert `(x, y, 0) ↦ subject` (U if the key is already present: pilot).
* 9 SORT2  second node of `infer (sort u)`: `sort subject`.
* 11 PROJ  rest of the `proj` step, `x` = the proj node, subject = the normalized scrutinee: `reduceProjCoreI`'s
           STUCK paths return `x` (no table entry; head not a constant; a cheap guard false: ctor, arg count,
           level count). Every other path is `U` (M3c): a literal scrutinee (`projLitToCtorI`), and all cheap guards
           true (`fireOk` and the certificate `projCertI` need inferIO/defeq, M3e/f). -/

set_option linter.unusedVariables false

-- nk:begin
def g47 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, s, x, j => 18446744073709551615
  | n + 1, s, x, j => if j == 0 then x else if bget s (3 * x) == 11 then g47 n s (bget s (3 * x + 1)) (j - 1)
    else 18446744073709551615

def n47 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, s, x, c => 18446744073709551615
  | n + 1, s, x, c => if bget s (3 * x) == 11 then n47 n s (bget s (3 * x + 1)) (c + 1) else c

def l47 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, s, x, c => 18446744073709551615
  | n + 1, s, x, c => if bget s (3 * x) == 10 then l47 n s (bget s (3 * x + 2)) (c + 1) else c

def v47 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, s, e, j, r0, vb => vb
  | n + 1, s, e, j, r0, vb =>
    if j < r0 then v47 n s e (j + 1) r0 (bpush vb (bget s (3 * g47 4294967296 s e j + 2))) else vb

def b47 : Nat → Buf × Buf × UInt64 × UInt64 → UInt64 → UInt64 → UInt64 → Buf × Buf × UInt64 × UInt64
  | 0, a, c, e, j => (let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2; (s, ht, na, 18446744073709551615))
  | n + 1, a, c, e, j =>
    let (s, r1) := a; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (s, ht, na, v)
    else if j == 0 then (s, ht, na, v)
    else b47 n (m32 s ht na c 11 v (bget s (3 * g47 4294967296 s e (j - 1) + 2))) c e (j - 1)
-- nk:end

-- G5 form (non-tail self-calls), part of nk since G5 landed on green (61e2054e)
-- nk:begin
def k48 : Nat → Buf → Buf → UInt64 → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → Buf × Buf × Buf × UInt64 × UInt64 → Buf × Buf × Buf × UInt64 × UInt64
  | 0, et, cb, vb, pt, lk, gw, c, op, q, l, f, d, x, y, z, w, a =>
    (let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    (mt, s, ht, na, 18446744073709551615))
  | n + 1, et, cb, vb, pt, lk, gw, c, op, q, l, f, d, x, y, z, w, a =>
    let (mt, r0) := a; let (s, r1) := r0; let (ht, r2) := r1; let (na, v) := r2;
    if v == 18446744073709551615 then (mt, s, ht, na, v)
    else if op == 0 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt (3 * q) x 0 (h31 c (3 * q) x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          k48 n et cb vb pt lk gw c 8 0 0 0 0 (3 * q) x 0 0
            (k48 n et cb vb pt lk gw c 1 q (l - 1) 4611686018427387904 d 0 0 0 0 (mt, s, ht, na, x))
        else (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 1 then
      (if f == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let t := bget s (3 * v);
        if t == 7 then (mt, s, ht, na, v)
        else if t == 6 then (mt, s, ht, na, v)
        else if t == 13 then (mt, s, ht, na, v)
        else if t == 12 then (mt, s, ht, na, v)
        else if t == 8 then (mt, s, ht, na, v)
        else if t == 17 then (mt, s, ht, na, v)
        else if t == 11 then
          (let h := h45 4294967296 s v;
          let m := n47 4294967296 s v 0;
          if h == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if m == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else k48 n et cb vb pt lk gw c 2 q l (f - 1) d v m 0 0 (k48 n et cb vb pt lk gw c 0 q l 0 d h 0 0 0 (mt, s, ht, na, v)))
        else if t == 18 then
          (if q == 0 then k48 n et cb vb pt lk gw c 11 q l f d v 0 0 0 (k48 n et cb vb pt lk gw c 4 0 l 0 d (bget s (3 * v + 1)) 0 0 0 (mt, s, ht, na, v))
          else k48 n et cb vb pt lk gw c 11 q l f d v 0 0 0 (k48 n et cb vb pt lk gw c 0 1 l 0 d (bget s (3 * v + 1)) 0 0 0 (mt, s, ht, na, v)))
        else (mt, s, ht, na, 18446744073709551615)))
    else if op == 2 then
      (if y == 0 then (mt, s, ht, na, v)
      else
        (let g := g47 4294967296 s x (y - 1);
        if g == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget s (3 * v) == 12 then
          (let lq := bget s (3 * v + 2);
          if bget s (3 * bget s (3 * lq + 2)) == 20 then
            k48 n et cb vb pt lk gw c 3 q l f d (bget s (3 * lq + 1)) x y (y - 1) (mt, s, ht, na, v)
          else (mt, s, ht, na, 18446744073709551615))
        else
          (let o := d46 et cb vb s v;
          if o == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if o == 0 then k48 n et cb vb pt lk gw c 2 q l f d x (y - 1) 0 0 (mt, m32 s ht na c 11 v (bget s (3 * g + 2)))
          else if bget cb o == 5 then (mt, s, ht, na, 18446744073709551615)
          else k48 n et cb vb pt lk gw c 2 q l f d x (y - 1) 0 0 (mt, m32 s ht na c 11 v (bget s (3 * g + 2))))))
    else if op == 3 then
      (if w == 0 then
        (let r := x34 (v47 4294967296 s y w z bnew) s ht na c 5 0 (z - w) x 0;
        k48 n et cb vb pt lk gw c 1 q l f d 0 0 0 0 (mt, r))
      else
        (let g := g47 4294967296 s y (w - 1);
        if g == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget s (3 * x) == 12 then
          (let lq := bget s (3 * x + 2);
          if bget s (3 * bget s (3 * lq + 2)) == 20 then k48 n et cb vb pt lk gw c 3 q l f d (bget s (3 * lq + 1)) y z (w - 1) (mt, s, ht, na, v)
          else (mt, s, ht, na, 18446744073709551615))
        else
          (let r := x34 (v47 4294967296 s y w z bnew) s ht na c 5 0 (z - w) x 0;
          k48 n et cb vb pt lk gw c 2 q l f d y w 0 0 (k48 n et cb vb pt lk gw c 1 q l f d 0 0 0 0 (mt, r)))))
    else if op == 4 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt 1 x 0 (h31 c 1 x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          k48 n et cb vb pt lk gw c 8 0 0 0 0 1 x 0 0
            (k48 n et cb vb pt lk gw c 5 0 (l - 1) 4611686018427387904 d 0 0 0 0 (mt, s, ht, na, x))
        else (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 5 then
      (if f == 0 then (mt, s, ht, na, 18446744073709551615)
      else k48 n et cb vb pt lk gw c 6 0 l f d 0 0 0 0 (k48 n et cb vb pt lk gw c 0 0 l 0 d v 0 0 0 (mt, s, ht, na, v)))
    else if op == 6 then
      (let f1 := bget s (3 * v + 1);
      if bget s (3 * v) == 11 then
        (if bget s (3 * f1) == 8 then
          (if bget s (3 * bget s (3 * f1 + 2)) == 9 then (mt, s, ht, na, 18446744073709551615)
          else k48 n et cb vb pt lk gw c 10 0 l f d 0 0 0 0 (mt, s, ht, na, v))
        else if bget s (3 * f1) == 11 then
          (let f2 := bget s (3 * f1 + 1);
          if bget s (3 * f2) == 8 then
            (if bget s (3 * bget s (3 * f2 + 2)) == 9 then (mt, s, ht, na, 18446744073709551615)
            else k48 n et cb vb pt lk gw c 10 0 l f d 0 0 0 0 (mt, s, ht, na, v))
          else k48 n et cb vb pt lk gw c 10 0 l f d 0 0 0 0 (mt, s, ht, na, v))
        else k48 n et cb vb pt lk gw c 10 0 l f d 0 0 0 0 (mt, s, ht, na, v))
      else k48 n et cb vb pt lk gw c 10 0 l f d 0 0 0 0 (mt, s, ht, na, v))
    else if op == 10 then
      (let o := d46 et cb vb s v;
      if o == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
      else if o == 0 then (mt, s, ht, na, v)
      else if bget cb o == 1 then
        (let h := h45 4294967296 s v;
        let ln := l47 4294967296 s (bget s (3 * h + 2)) 0;
        if ln == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if ln == bget cb (o + 2) then
          (let m := n47 4294967296 s v 0;
          if m == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else
          let r := c40 et cb vb s ht na c (bget s (3 * h + 1)) (bget s (3 * h + 2));
          k48 n et cb vb pt lk gw c 5 0 l (f - 1) d 0 0 0 0 (mt, b47 4294967296 r c v m))
        else (mt, s, ht, na, v))
      else (mt, s, ht, na, v))
    else if op == 7 then
      (if l == 0 then (mt, s, ht, na, 18446744073709551615)
      else
        (let j := y31 4294967296 mt 2 x 0 (h31 c 2 x 0);
        if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
        else if bget mt (4 * j) == 0 then
          (let t := bget s (3 * x);
          if t == 7 then k48 n et cb vb pt lk gw c 8 0 0 0 0 2 x 0 0 (k48 n et cb vb pt lk gw c 9 0 0 0 0 0 0 0 0
            (mt, m32 s ht na c 1 (bget s (3 * x + 1)) 0))
          else if t == 6 then
            (if bget s (3 * x + 1) < d then k48 n et cb vb pt lk gw c 8 0 0 0 0 2 x 0 0 (mt, s, ht, na, bget s (3 * x + 2))
            else (mt, s, ht, na, 18446744073709551615))
          else if t == 8 then
            (let o := f38 et cb vb (bget s (3 * x + 1));
            if o == 0 then (mt, s, ht, na, 18446744073709551615)
            else if bget cb o == 6 then (mt, s, ht, na, 18446744073709551615)
            else if l47 4294967296 s (bget s (3 * x + 2)) 0 == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
            else if l47 4294967296 s (bget s (3 * x + 2)) 0 == bget cb (o + 2) then
              k48 n et cb vb pt lk gw c 8 0 0 0 0 2 x 0 0
                (mt, c39 et cb vb s ht na c (bget s (3 * x + 1)) (bget s (3 * x + 2)))
            else (mt, s, ht, na, 18446744073709551615))
          else if t == 17 then
            (let g := bget lk (bget s (3 * x + 1));
            if bget gw g == 1 then
              (let ni := bget gw (g + 2);
              if ni == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
              else
                (let r := m32 s ht na c 9 0 0;
                let (s1, r1) := r; let (ht1, r2) := r1; let (na1, v1) := r2;
                if v1 == 18446744073709551615 then (mt, s1, ht1, na1, 18446744073709551615)
                else k48 n et cb vb pt lk gw c 8 0 0 0 0 2 x 0 0 (mt, m32 s1 ht1 na1 c 8 ni v1)))
            else (mt, s, ht, na, 18446744073709551615))
          else (mt, s, ht, na, 18446744073709551615))
        else (mt, s, ht, na, bget mt (4 * j + 3))))
    else if op == 8 then
      (let j := y31 4294967296 mt x y 0 (h31 c x y 0);
      if j == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
      else if bget mt (4 * j) == 0 then (w31 mt j x y 0 v, s, ht, na, v)
      else (mt, s, ht, na, 18446744073709551615))
    else if op == 9 then (mt, m32 s ht na c 7 v 0)
    else if op == 11 then
      (if bget s (3 * v) == 17 then (mt, s, ht, na, 18446744073709551615)
      else
        (let pq := bget s (3 * x + 2);
        let o := p42 pt cb vb (bget s (3 * pq + 1)) (bget s (3 * pq + 2));
        if o == 0 then (mt, s, ht, na, x)
        else
          (let h := h45 4294967296 s v;
          if h == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
          else if bget s (3 * h) == 8 then
            (let m := n47 4294967296 s v 0;
            let ln := l47 4294967296 s (bget s (3 * h + 2)) 0;
            if m == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
            else if ln == 18446744073709551615 then (mt, s, ht, na, 18446744073709551615)
            else if bget s (3 * h + 1) == g40 cb o 1 then
              (if m < g40 cb o 0 then (mt, s, ht, na, x)
              else if m - g40 cb o 0 == g40 cb o 2 then
                (if ln == bget cb (o + 2) then (mt, s, ht, na, 18446744073709551615) else (mt, s, ht, na, x))
              else (mt, s, ht, na, x))
            else (mt, s, ht, na, x))
          else (mt, s, ht, na, x))))
    else (mt, s, ht, na, 18446744073709551615)
-- nk:end
