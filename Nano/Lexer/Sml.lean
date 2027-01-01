/- Nano/Lexer/Sml: the code of the small forms (specification: `SmlSpec.sml`).  Testing/notes/ARRAYS.md, step 1.  An empty result: rejected. -/
import Nano.Lexer.Dsg
set_option linter.unusedVariables false
namespace C

-- `SmlSpec.amp`, the tokens from i to e: `@&` only behind `:` and `→` (k = 1)
def t500 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, k, o => bnew
  | n + 1, t, e, i, k, o =>
    if i < e then
      let j := t0 t i;
      if bget t i == 67 then (if k == 1 then t500 n t e j 0 o else bnew)
      else t500 n t e j (if bget t i == 8 then 1 else if bget t i == 17 then 1 else 0) (t6 16777216 t i j o)
    else o

-- the depth behind the token k
def t502 (k d : UInt64) : UInt64 :=
  if k == 6 then d + 1 else if k == 30 then d + 1 else if (if k == 7 then k1 else if k == 31 then 1 else 0) == 1 then (if d == 0 then 0 else d - 1) else d
-- `SmlSpec.upTo`: the first token c1, c2 or `)` outside parentheses (d open) from i on, or e
def t501 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, c1, c2, i, d => e
  | n + 1, t, e, c1, c2, i, d =>
    if i < e then
      if (if d == 0 then (if bget t i == c1 then k1 else if bget t i == c2 then k1 else if bget t i == 7 then 1 else 0) else 0) == 1 then i
      else t501 n t e c1 c2 (t0 t i) (t502 (bget t i) d)
    else e

/-! `SmlSpec.defn`: parameters in front of the `:` of a def with equations -/
-- the end of the names at i
def t503 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i => i
  | n + 1, t, e, i => if (if i < e then bget t i else 0) == 14 then t503 n t e (t0 t i) else i
-- `SmlSpec.grp` at i: where the `:` and the `)` of `( a b : T )` are (0: no group)
def t504 (t : Buf) (e i : UInt64) : UInt64 × UInt64 :=
  let p := if (if i < e then bget t i else 0) == 6 then t503 16777216 t e (i + 1) else 0;
  if (if p == 0 then 0 else if p == i + 1 then 0 else if p < e then bget t p else 0) == 8 then
    let q := t501 16777216 t e 7 7 (p + 1) 0;
    if (if q == p + 1 then 0 else if q < e then bget t q else 0) == 7 then (p, q) else (0, 0)
  else (0, 0)
-- `T →` for each name in [i, p); T: [a, b)
def t505 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, a, b, o => o
  | n + 1, t, i, p, a, b, o => if i < p then t505 n t (t0 t i) p a b (t26 (t6 16777216 t a b o) 17) else o
-- `SmlSpec.arrows` of [i, e)
def t506 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, o => o
  | n + 1, t, e, i, o =>
    let (p, q) := t504 t e i;
    if (if p == 0 then 0 else if q + 1 < e then bget t (q + 1) else 0) == 17 then t506 n t e (q + 2) (t505 16777216 t (i + 1) p (p + 1) q o)
    else
      let u := t501 16777216 t e 17 17 i 0;
      if (if u < e then bget t u else 0) == 17 then t506 n t e (u + 1) (t26 (t6 16777216 t i u o) 17) else t6 16777216 t i e o
-- the end of the groups at i
def t507 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i => i
  | n + 1, t, e, i =>
    let (p, q) := t504 t e i;
    if p == 0 then i else t507 n t e (q + 1)
-- `T →` for each name of the groups in [i, u)
def t508 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, u, o => o
  | n + 1, t, e, i, u, o =>
    if i < u then
      let (p, q) := t504 t e i;
      t508 n t e (q + 1) u (t505 16777216 t (i + 1) p (p + 1) q o)
    else o
-- `a ,` for each name in [i, p), and for each name of the groups in [i, u)
def t509 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, o => o
  | n + 1, t, i, p, o => if i < p then t509 n t (t0 t i) p (t26 (t6 16777216 t i (t0 t i) o) 15) else o
def t510 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, u, o => o
  | n + 1, t, e, i, u, o =>
    if i < u then
      let (p, q) := t504 t e i;
      t510 n t e (q + 1) u (t509 16777216 t (i + 1) p o)
    else o
-- `SmlSpec.clauses` from i on: the names of the groups in [a, u) in front of every clause's patterns (m = 1: in a pattern)
def t511 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, a, u, i, m, d, o => o
  | n + 1, t, e, a, u, i, m, d, o =>
    if i < e then
      let j := t0 t i;
      let k := if d == 0 then bget t i else 0;
      if k == 18 then t511 n t e a u j 1 d (t510 16777216 t e a u (t26 o 18))
      else if k == 19 then t511 n t e a u j 0 d (t26 o 19)
      else if (if k == 14 then (if m == 0 then t2 t i j else 0) else 0) == 1 then t6 16777216 t i e o
      else t511 n t e a u j m (t502 (bget t i) d) (t6 16777216 t i j o)
    else o
-- `SmlSpec.defn` of [i, e), its name at i.  Empty: too long
def t512 (t : Buf) (e i : UInt64) (o : Buf) : Buf :=
  let j := if i < e then t0 t i else e;
  let u := t507 16777216 t e j;
  if (if u < e then bget t u else 0) == 8 then
    let b := t501 16777216 t e 18 9 (u + 1) 0;
    let s := t506 16777216 t b (u + 1) bnew;
    if bsize s < 16777216 then
      if (if (if b < e then bget t b else 0) == 18 then (if j == u then 0 else t157 16777216 s 0 1) else 0) == 1 then
        t511 16777216 t e j u b 0 0 (t6 16777216 s 0 (bsize s) (t508 16777216 t e j u (t26 (t6 16777216 t i j o) 8)))
      else t6 16777216 t b e (t6 16777216 s 0 (bsize s) (t6 16777216 t i (u + 1) o))
    else bnew
  else t6 16777216 t i e o
end C
