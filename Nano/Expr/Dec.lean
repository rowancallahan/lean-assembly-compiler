/- Nano/Expr/Dec: the DECODER D in nano's bootstrap subset (EXPR.md §9 step 3): E's S-compact output (an Expr table)
→ nano source text. Tested, not proved (check_D.sh, byte for byte), equal to the reference `ExprSpec.decProg` for
ops 1..7 only: DecStr has no `^^^ / %`. Driver `m x = w99 x`. Passes: expand ` !k` phrases to bytes `b`; tokenize to `t`
(5 words per token: kind, name start, name length, code or number, subtree end; kinds 1 `@`, 2 const, 3 `\`,
4 `>`, 5 `h`, 6 `=`, 7 `#`, 8 `n`, 9 `D`, 10 def name, 11 `R`; a const's code is `dh` of its name's hash);
subtree ends right to left; then per def a work list `s` (3 words per item: kind, node, depth; kinds 1 phrase `dw`,
2 term, 3 type, 4 binder name, 5 a token's name, 6 decimal, 7 def). -/
import Nano.Main.Prelude
import Nano.Expr.EmitStr
import Nano.Expr.DecStr
set_option linter.unusedVariables false
namespace C

def w0 (b : Buf) (j v : UInt64) : Buf := if j < bsize b then bset b j v else bpush b v

/-! ## expand: E's ` !k` (phrase k of `ew`) into bytes; `b` with logical length `n` -/
def w1 : Nat → Buf → UInt64 → UInt64 → Buf × UInt64
  | 0, b, n, w => (b, n)
  | k + 1, b, n, w => if w == 0 then (b, n) else w1 k (w0 b n (w &&& 255)) (n + 1) (w >>> 8)

def w2 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, b, n, i, j => (b, n)
  | k + 1, b, n, i, j =>
    let w := ew i j;
    let (b1, n1) := w1 9 b n w;
    if (w >>> 56) == 0 then (b1, n1) else w2 k b1 n1 i (j + 1)

/-- a decimal number in x from i: (value, next index) -/
def w3 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, x, i, v => (v, i)
  | k + 1, x, i, v =>
    if i < len x then
      (let c := rd x i;
       if 47 < c then (if c < 58 then w3 k x (i + 1) (v * 10 + (c - 48)) else (v, i)) else (v, i))
    else (v, i)

def w4 : Nat → List UInt8 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, x, i, b, n => (b, n)
  | k + 1, x, i, b, n =>
    if i < len x then
      (if rd x i == 33 then
        (let (v, i1) := w3 32 x (i + 1) 0;
         let (b1, n1) := w2 32 b (n - 1) v 0;
         w4 k x i1 b1 n1)
       else w4 k x (i + 1) (w0 b n (rd x i)) (n + 1))
    else (b, n)

/-! ## tokens -/
def w5 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, n, i => i
  | k + 1, b, n, i =>
    if i < n then (if bget b i == 32 then w5 k b n (i + 1) else if bget b i == 10 then w5 k b n (i + 1) else i) else i

def w6 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, n, i => i
  | k + 1, b, n, i =>
    if i < n then (if bget b i == 32 then i else if bget b i == 10 then i else w6 k b n (i + 1)) else i

/-- a name from i to e, up to a level suffix `.{`: (its end, its hash) -/
def w7 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, b, i, e, h => (i, h)
  | k + 1, b, i, e, h =>
    if i < e then
      (if bget b i == 46 then
        (if i + 1 < e then (if bget b (i + 1) == 123 then (i, h) else w7 k b (i + 1) e (h * 131 + 46))
         else w7 k b (i + 1) e (h * 131 + 46))
       else w7 k b (i + 1) e (h * 131 + bget b i))
    else (i, h)

def w8 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, i, e, v => v
  | k + 1, b, i, e, v => if i < e then w8 k b (i + 1) e (v * 10 + (bget b i - 48)) else v

def w9 (t : Buf) (q k a l c : UInt64) : Buf := w0 (w0 (w0 (w0 (w0 t q k) (q + 1) a) (q + 2) l) (q + 3) c) (q + 4) 0

def w10 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, b, n, i, t, m => (t, m)
  | k + 1, b, n, i, t, m =>
    let i1 := w5 16777216 b n i;
    if i1 < n then
      (let e := w6 16777216 b n i1;
       let ch := bget b i1;
       if ch == 99 then
         (if e == i1 + 1 then
           (let a := w5 16777216 b n e;
            let e2 := w6 16777216 b n a;
            let (ne, h) := w7 16777216 b a e2 0;
            w10 k b n e2 (w9 t (5 * m) 2 a (ne - a) (dh h)) (m + 1))
          else w10 k b n e t m)
       else if ch == 68 then
         (if e == i1 + 1 then
           (let a := w5 16777216 b n e;
            let e2 := w6 16777216 b n a;
            w10 k b n e2 (w9 (w9 t (5 * m) 9 0 0 0) (5 * (m + 1)) 10 a (e2 - a) 0) (m + 2))
          else w10 k b n e t m)
       else if ch == 64 then w10 k b n e (w9 t (5 * m) 1 0 0 0) (m + 1)
       else if ch == 92 then w10 k b n e (w9 t (5 * m) 3 0 0 0) (m + 1)
       else if ch == 62 then w10 k b n e (w9 t (5 * m) 4 0 0 0) (m + 1)
       else if ch == 104 then w10 k b n e (w9 t (5 * m) 5 0 0 0) (m + 1)
       else if ch == 61 then w10 k b n e (w9 t (5 * m) 6 0 0 0) (m + 1)
       else if ch == 35 then w10 k b n e (w9 t (5 * m) 7 0 0 (w8 32 b (i1 + 1) e 0)) (m + 1)
       else if ch == 110 then w10 k b n e (w9 t (5 * m) 8 0 0 (w8 32 b (i1 + 1) e 0)) (m + 1)
       else w10 k b n e (w9 t (5 * m) 11 0 0 0) (m + 1))
    else (t, m)

/-! ## subtree ends, right to left (stack `s` of subtree starts, size q) -/
def w11 (k : UInt64) : UInt64 :=
  if k == 1 then 2 else if k == 3 then 2 else if k == 4 then 2 else if k == 5 then 3 else if k == 6 then 3 else 0

def w12 : Nat → Buf → UInt64 → Buf → UInt64 → Buf × Buf
  | 0, t, j, s, q => (t, s)
  | k + 1, t, j, s, q =>
    if j == 0 then (t, s) else
    let i := j - 1;
    let kd := bget t (5 * i);
    if kd == 9 then w12 k t i s q
    else if kd == 10 then w12 k t i s q
    else if kd == 11 then w12 k t i s q
    else
      (let c := w11 kd;
       let e := (if c == 0 then i + 1 else bget t (5 * (bget s (q - c)) + 4));
       w12 k (bset t (5 * i + 4) e) i (w0 s (q - c) i) (q - c + 1))

/-! ## printing -/
def w13 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, w => o
  | k + 1, x, o, w => if w == 0 then o else w13 k x (put o (w &&& 255)) (w >>> 8)

/-- phrase i of `dw` from word j -/
def w14 : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → List UInt8
  | 0, x, o, i, j => o
  | k + 1, x, o, i, j =>
    let w := dw i j;
    if (w >>> 56) == 0 then w13 9 x o w else w14 k x (w13 9 x o w) i (j + 1)

def w15 : Nat → UInt64 → UInt64 → UInt64
  | 0, i, a => a
  | k + 1, i, a => if i == 0 then a else w15 k (i - 1) (a * 10)

def w16 : Nat → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, v, p, c => (c, v)
  | k + 1, v, p, c => if v < p then (c, v) else w16 k (v - p) p (c + 1)

def w17 : Nat → List UInt8 → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8
  | 0, x, o, v, i, z => o
  | k + 1, x, o, v, i, z =>
    let (c, u) := w16 16 v (w15 20 i 1) 0;
    let o1 := (if c == 0 then (if z == 0 then (if i == 0 then put o 48 else o) else put o 48) else put o (48 + c));
    if i == 0 then o1 else w17 k x o1 u (i - 1) (z ||| c)

/-- decimal -/
def w18 (x : List UInt8) (o : List UInt8) (v : UInt64) : List UInt8 := w17 21 x o v 19 0

/-- c letters z -/
def w19 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, c => o
  | k + 1, x, o, c => if c == 0 then o else w19 k x (put o 122) (c - 1)

/-- the bytes of b from i to e -/
def w20 : Nat → List UInt8 → List UInt8 → Buf → UInt64 → UInt64 → List UInt8
  | 0, x, o, b, i, e => o
  | k + 1, x, o, b, i, e => if i < e then w20 k x (put o (bget b i)) b (i + 1) e else o

def w21 (s : Buf) (q k p d : UInt64) : Buf := w0 (w0 (w0 s q k) (q + 1) p) (q + 2) d

/-- the application spine from h: arguments' subtree starts into r from `base` (rightmost first): (r, (head, count)) -/
def w22 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → Buf × (UInt64 × UInt64)
  | 0, t, h, r, base, c => (r, (h, c))
  | k + 1, t, h, r, base, c =>
    if bget t (5 * h) == 1 then w22 k t (h + 1) (w0 r (base + c) (bget t (5 * (h + 1) + 4))) base (c + 1)
    else (r, (h, c))

/-- the end of node p -/
def w23 (t : Buf) (p : UInt64) : UInt64 := bget t (5 * p + 4)

/-- items " a_i" for the arguments i .. c-1 (r from base, rightmost first) at depth d -/
def w24 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, t, r, base, c, i, d, s, q => (s, q)
  | k + 1, t, r, base, c, i, d, s, q =>
    if i < c then w24 k t r base c (i + 1) d (w21 (w21 s q 1 19 0) (q + 3) 2 (bget r (base + c - 1 - i)) d) (q + 6)
    else (s, q)

/-- items for a term node p at depth d, in output order from q: (r, (s, q)) -/
def w25 (t r s : Buf) (q p d : UInt64) : Buf × (Buf × UInt64) :=
  let kd := bget t (5 * p);
  if kd == 7 then (r, (w21 s q 4 (d - 1 - bget t (5 * p + 3)) 0, q + 3))
  else if kd == 5 then
    (let v := w23 t (p + 1);
     let bb := w23 t v;
     (r, (w21 (w21 (w21 (w21 (w21 (w21 (w21 s q 1 9 0) (q + 3) 4 d 0) (q + 6) 1 2 0) (q + 9) 2 v d) (q + 12) 1 10 0)
       (q + 15) 2 bb (d + 1)) (q + 18) 1 11 0, q + 21)))
  else if kd == 6 then
    (let v := w23 t (p + 1);
     let bb := w23 t v;
     (r, (w21 (w21 (w21 (w21 (w21 (w21 (w21 s q 1 9 0) (q + 3) 4 d 0) (q + 6) 1 2 0) (q + 9) 2 v d) (q + 12) 1 10 0)
       (q + 15) 2 bb (d + 1)) (q + 18) 1 11 0, q + 21)))
  else
    (let (r1, z) := w22 16777216 t p r 0 0;
     let (h, c) := z;
     let code := bget t (5 * h + 3);
     if code == 1 then (r1, (w21 s q 6 (bget t (5 * (bget r1 (c - 2)) + 3)) 0, q + 3))
     else if code == 2 then
       (let (r2, z2) := w22 16777216 t (bget r1 (c - 2)) r1 c 0;
        let (h2, c2) := z2;
        let tt := bget r2 (c - 4);
        let ee := bget r2 (c - 5);
        if bget t (5 * h2 + 3) == 3 then
          (let (r3, z3) := w22 16777216 t (bget r2 (c + c2 - 2)) r2 (c + c2) 0;
           let (h3, c3) := z3;
           let a := bget r3 (c + c2 + c3 - 3);
           let b := bget r3 (c + c2 + c3 - 4);
           (r3, (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 s q 1 12 0) (q + 3) 2 a d) (q + 6) 1 13 0) (q + 9) 2 b d)
             (q + 12) 1 15 0) (q + 15) 2 tt d) (q + 18) 1 16 0) (q + 21) 2 ee d) (q + 24) 1 11 0, q + 27)))
        else
          (let a := bget r2 (c + c2 - 3);
           let b := bget r2 (c + c2 - 4);
           (r2, (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 s q 1 12 0) (q + 3) 2 a d) (q + 6) 1 14 0) (q + 9) 2 b d)
             (q + 12) 1 15 0) (q + 15) 2 tt d) (q + 18) 1 16 0) (q + 21) 2 ee d) (q + 24) 1 11 0, q + 27))))
     else if code == 6 then
       (let a := bget r1 (c - 3);
        let b := bget r1 (c - 4);
        (r1, (w21 (w21 (w21 (w21 (w21 s q 1 18 0) (q + 3) 2 a d) (q + 6) 1 17 0) (q + 9) 2 b d) (q + 12) 1 11 0, q + 15)))
     else if code == 7 then
       (let v := bget r1 (c - 4);
        let l1 := bget r1 (c - 5);
        let l2 := w23 t (l1 + 1);
        let body := w23 t (l2 + 1);
        (r1, (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 (w21 s q 1 36 0) (q + 3) 4 d 0) (q + 6) 1 17 0) (q + 9) 4 (d + 1) 0)
          (q + 12) 1 37 0) (q + 15) 2 v d) (q + 18) 1 10 0) (q + 21) 2 body (d + 2)) (q + 24) 1 11 0, q + 27)))
     else if code == 8 then (r1, (w21 s q 1 20 0, q + 3))
     else if 10 < code then
       (if code < 21 then
         (let a := bget r1 (c - 5);
          let b := bget r1 (c - 6);
          (r1, (w21 (w21 (w21 (w21 (w21 s q 1 18 0) (q + 3) 2 a d) (q + 6) 1 (if code < 18 then code + 18 else code + 22) 0) (q + 9) 2 b d) (q + 12) 1 11 0,
            q + 15)))
        else
          (if c == 0 then (r1, (w21 s q 5 h 0, q + 3))
           else
            (let (s1, q1) := w24 1048576 t r1 0 c 0 d (w21 (w21 s q 1 18 0) (q + 3) 5 h 0) (q + 6);
             (r1, (w21 s1 q1 1 11 0, q1 + 3)))))
     else
       (if c == 0 then (r1, (w21 s q 5 h 0, q + 3))
        else
         (let (s1, q1) := w24 1048576 t r1 0 c 0 d (w21 (w21 s q 1 18 0) (q + 3) 5 h 0) (q + 6);
          (r1, (w21 s1 q1 1 11 0, q1 + 3)))))

/-- items for a type node p -/
def w26 (t r s : Buf) (q p : UInt64) : Buf × (Buf × UInt64) :=
  if bget t (5 * p) == 2 then (r, (w21 s q 1 (bget t (5 * p + 3)) 0, q + 3))
  else
    (let (r1, z) := w22 16777216 t p r 0 0;
     let (h, c) := z;
     if bget t (5 * h + 3) == 24 then (r1, (w21 s q 1 24 0, q + 3))
     else
       (let a := bget r1 (c - 1);
        let b := bget r1 (c - 2);
        (r1, (w21 (w21 (w21 (w21 (w21 s q 1 18 0) (q + 3) 3 a 0) (q + 6) 1 25 0) (q + 9) 3 b 0) (q + 12) 1 11 0, q + 15))))

/-- the Π-chain from h: parameter types into r: (r, (result, count)) -/
def w27 : Nat → Buf → UInt64 → Buf → UInt64 → Buf × (UInt64 × UInt64)
  | 0, t, h, r, c => (r, (h, c))
  | k + 1, t, h, r, c =>
    if bget t (5 * h) == 4 then w27 k t (w23 t (h + 1)) (w0 r c (h + 1)) (c + 1) else (r, (h, c))

/-- strip c λs from q -/
def w28 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, q, c => q
  | k + 1, t, q, c => if c == 0 then q else w28 k t (w23 t (q + 1)) (c - 1)

/-- items "T_i → " for the state types i .. c-1 -/
def w29 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, r, i, c, s, q => (s, q)
  | k + 1, r, i, c, s, q =>
    if i < c then w29 k r (i + 1) c (w21 (w21 s q 3 (bget r i) 0) (q + 3) 1 4 0) (q + 6) else (s, q)

/-- binder names i .. c-1 joined by ", " (i > 1: a ", " first) -/
def w30 : Nat → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, i, c, s, q => (s, q)
  | k + 1, i, c, s, q =>
    if i < c then (if i == 1 then w30 k (i + 1) c (w21 s q 4 1 0) (q + 3)
                   else w30 k (i + 1) c (w21 (w21 s q 1 17 0) (q + 3) 4 i 0) (q + 6))
    else (s, q)

/-- parameter groups " (v_i : T_i)" for i .. c-1 -/
def w31 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, r, i, c, s, q => (s, q)
  | k + 1, r, i, c, s, q =>
    if i < c then
      w31 k r (i + 1) c (w21 (w21 (w21 (w21 (w21 s q 1 28 0) (q + 3) 4 i 0) (q + 6) 1 1 0) (q + 9) 3 (bget r i) 0) (q + 12) 1 11 0)
        (q + 15)
    else (s, q)

/-- items for the def at token p (`D`) -/
def w32 (t r s : Buf) (q p : UInt64) : Buf × (Buf × UInt64) :=
  let (r1, z) := w27 16777216 t (p + 2) r 0;
  let (res, k) := z;
  let body := w28 16777216 t (w23 t (p + 2)) k;
  let (r2, z2) := w22 16777216 t body r1 k 0;
  let (h, c) := z2;
  let lp := (if bget t (5 * h + 3) == 10 then (if c == 4 then (if bget t (5 * (bget r2 (k + 2))) == 7 then
    (if bget t (5 * (bget r2 (k))) == 3 then 1 else 0) else 0) else 0) else c &&& 0);
  if lp == 1 then
    (let zz := bget r2 (k + 1);
     let ss := w23 t ((bget r2 k) + 1);
     let (s1, q1) := w29 16777216 r2 1 k (w21 (w21 (w21 (w21 s q 1 0 0) (q + 3) 5 (p + 1) 0) (q + 6) 1 1 0) (q + 9) 1 3 0) (q + 12);
     let (s2, q2) := w30 16777216 1 k (w21 (w21 s1 q1 3 res 0) (q1 + 3) 1 5 0) (q1 + 6);
     let (s3, q3) := w30 16777216 1 k (w21 (w21 (w21 (w21 (w21 s2 q2 1 6 0) (q2 + 3) 2 zz k) (q2 + 6) 1 7 0) (q2 + 9) 4 k 0) (q2 + 12) 1 8 0) (q2 + 15);
     (r2, (w21 (w21 s3 q3 1 6 0) (q3 + 3) 2 ss (k + 1), q3 + 6)))
  else
    (let (s1, q1) := w31 16777216 r2 0 k (w21 (w21 s q 1 0 0) (q + 3) 5 (p + 1) 0) (q + 6);
     (r2, (w21 (w21 (w21 (w21 s1 q1 1 1 0) (q1 + 3) 3 res 0) (q1 + 6) 1 2 0) (q1 + 9) 2 body k, q1 + 12)))

/-- swap the items at i and j -/
def w33 (s : Buf) (i j : UInt64) : Buf :=
  let a0 := bget s i;
  let a1 := bget s (i + 1);
  let a2 := bget s (i + 2);
  let b0 := bget s j;
  let b1 := bget s (j + 1);
  let b2 := bget s (j + 2);
  bset (bset (bset (bset (bset (bset s i b0) (i + 1) b1) (i + 2) b2) j a0) (j + 1) a1) (j + 2) a2

def w34 : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, s, i, j => s
  | k + 1, s, i, j => if i < j then w34 k (w33 s i j) (i + 3) (j - 3) else s

/-- run the work list (top at q - 3): (r, (s, o)); L = binder-prefix length -/
def w35 : Nat → List UInt8 → Buf → Buf → Buf → Buf → UInt64 → UInt64 → List UInt8 → Buf × (Buf × List UInt8)
  | 0, x, b, t, r, s, q, l, o => (r, (s, o))
  | k + 1, x, b, t, r, s, q, l, o =>
    if q == 0 then (r, (s, o)) else
    let it := bget s (q - 3);
    let p := bget s (q - 2);
    let d := bget s (q - 1);
    if it == 1 then w35 k x b t r s (q - 3) l (w14 8 x o p 0)
    else if it == 4 then w35 k x b t r s (q - 3) l (w18 x (w19 1048576 x o l) p)
    else if it == 5 then w35 k x b t r s (q - 3) l (w20 16777216 x o b (bget t (5 * p + 1)) (bget t (5 * p + 1) + bget t (5 * p + 2)))
    else if it == 6 then w35 k x b t r s (q - 3) l (w18 x o p)
    else
      (let (r1, z) := (if it == 2 then w25 t r s (q - 3) p d else if it == 3 then w26 t r s (q - 3) p else w32 t r s (q - 3) p);
       let (s1, q1) := z;
       w35 k x b t r1 (w34 1048576 s1 (q - 3) (q1 - 3)) q1 l o)

/-- the longest def name, from token j on -/
def w36 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, j, m, l => l
  | k + 1, t, j, m, l =>
    if j < m then w36 k t (j + 1) m (if bget t (5 * j) == 10 then (if l < bget t (5 * j + 2) then bget t (5 * j + 2) else l) else l)
    else l

/-- every def from token j (a `D`) -/
def w37 : Nat → List UInt8 → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, t, r, s, j, m, l, o => o
  | k + 1, x, b, t, r, s, j, m, l, o =>
    if j < m then
      (let nx := w23 t (w23 t (j + 2));
       let (r1, z) := w35 1073741824 x b t r (w21 s 0 7 j 0) 3 l o;
       let (s1, o1) := z;
       if nx < m then w37 k x b t r1 s1 nx m l (w14 8 x o1 26 0) else w14 8 x o1 27 0)
    else o

def w99 (x : List UInt8) : List UInt8 :=
  let (b, n) := w4 16777216 x 0 bnew 0;
  let (t, m) := w10 16777216 b n 0 bnew 0;
  if m == 0 then [] else
  if bget t 0 == 11 then w14 8 x [] 39 0 else
  let (t1, s) := w12 16777216 t m bnew 0;
  let l := w36 16777216 t1 0 m 0 + 1;
  w37 1048576 x b t1 bnew s 0 m l []

end C
