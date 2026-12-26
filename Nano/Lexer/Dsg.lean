/- Nano/Lexer: the MATCH DESUGAR stage `t10` between the lexer (`s10`) and the parser (`y16`) (exp-syntax,
Testing/notes/SYNTAX_EXP.md §2; specification: `DsSpec.ds`, Nano/Lexer/DsSpec.lean).
Token words in, token words out (or the EMPTY Buf: reject).  `match E with | 3 => a | 7 => b | y => c` becomes
`let μ := E; if μ == 3 then a else if μ == 7 then b else let y := μ; c` (μ = the identifier spelled `$`, not a Lean
name); `| _ =>` becomes `else`; a first arm `| (x, y) =>` becomes `let (x, y) := μ;`.  `match` and `with` are the
identifiers with those spellings (Lean keywords).  Per paren depth d one cell: 0 no match, 1 a match still needing a
catch-all arm, 2 a match with its catch-all arm.  A match ends at the `)` of its depth, at the next `def` or at the end;
it must have its catch-all arm by then.  `|` at a depth whose cell is 1 is an arm, 2 is rejected, 0 is copied.
A text with no `match` token (`t11`) is passed through unchanged, without allocating (same memory as before).
`t10` first checks the scope frame (`DsSpec.frame`): `t19` finds whether a scope marker (48-51) occurs (no: the
tokens pass unchanged, no allocation); then `t16` copies the tokens between the markers, with the open scopes' name
positions in `s` (depth `d`, 0 = unnamed section; `t18` sets an entry; `t17` compares names).  `t20` is the desugaring.
`t12` first rejects a match with two literal arms of the same value (`DsSpec.dupOk`): each open match (per depth, `s`)
has an id; the literals seen are appended to `u` as (id, 8 value words), `t13`/`t14` look one up, `t15` adds one.
An or-pattern of literals `| 3 | 7 | 9 =>` becomes `if (if μ == 3 then μ else if μ == 7 then μ else 9) == μ then`
(`t23`, from the first literal; `DsSpec.lits`, `orCode`); `t24` is its part of the `t12` check (each literal is looked up
and added).
Two scrutinees `match E , F with | p , q => …` (`DsSpec.pat2`, `armCode2`): while a scrutinee is read its depth's cell is
4 (one scrutinee) or 5 (two), `(`/`)` inside it open and close cells, a `,` at cell 4 emits `; let μ' :=` (`t33`: μ' is
`$$`); `t31` is an arm's patterns and code (cell 3: open, 2: closed); `t26` is its part of the `t12` check
(`DsSpec.add2`; `t28`: the key of a pair of literals; `t35`: a `,` follows the arm's first token). -/
import Nano.Main.Chain
set_option linter.unusedVariables false
namespace C

def t1 : Nat → Buf → UInt64 → UInt64
  | 0, t, j => 0
  | n + 1, t, j => if j < bsize t then if bget t j == 0 then j + 1 else if bget t j == 1 then if j + 1 < bsize t then t1 n t (j + 2) else 0 else 0 else 0

def t0 (t : Buf) (i : UInt64) : UInt64 :=
  if bget t i == 5 then if i + 8 < bsize t then i + 9 else 0
  else if bget t i == 14 then t1 16777216 t (i + 1)
  else i + 1

def t2 (t : Buf) (i e : UInt64) : UInt64 :=
  if e == i + 12 then if bget t i == 14 then if bget t (i + 1) == 1 then if bget t (i + 2) == 109 then if bget t (i + 3) == 1 then if bget t (i + 4) == 97 then if bget t (i + 5) == 1 then if bget t (i + 6) == 116 then if bget t (i + 7) == 1 then if bget t (i + 8) == 99 then if bget t (i + 9) == 1 then if bget t (i + 10) == 104 then if bget t (i + 11) == 0 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0

def t3 (t : Buf) (i e : UInt64) : UInt64 :=
  if e == i + 10 then if bget t i == 14 then if bget t (i + 1) == 1 then if bget t (i + 2) == 119 then if bget t (i + 3) == 1 then if bget t (i + 4) == 105 then if bget t (i + 5) == 1 then if bget t (i + 6) == 116 then if bget t (i + 7) == 1 then if bget t (i + 8) == 104 then if bget t (i + 9) == 0 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0

def t4 (t : Buf) (i e : UInt64) : UInt64 :=
  if e == i + 4 then if bget t i == 14 then if bget t (i + 1) == 1 then if bget t (i + 2) == 95 then if bget t (i + 3) == 0 then 1 else 0 else 0 else 0 else 0 else 0

def t5 (o : Buf) : Buf := bpush (bpush (bpush (bpush o 14) 1) 36) 0

def t6 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, o => o
  | n + 1, t, a, b, o => if a < b then t6 n t (a + 1) b (bpush o (bget t a)) else o

def t8 (t : Buf) (j : UInt64) (o : Buf) : UInt64 × Buf :=
  let x := t0 t (j + 1);
  if bget t (j + 1) == 14 then if x == 0 then (0, bnew) else if bget t x == 15 then if bget t (x + 1) == 14 then
    let y := t0 t (x + 1);
    if y == 0 then (0, bnew) else if bget t y == 7 then if bget t (y + 1) == 19 then
      if t2 t (j + 1) x == 1 then (0, bnew) else if t3 t (j + 1) x == 1 then (0, bnew)
      else if t2 t (x + 1) y == 1 then (0, bnew) else if t3 t (x + 1) y == 1 then (0, bnew) else
      ((y + 2) * 4 + 2, bpush (t5 (bpush (bpush (t6 16777216 t (x + 1) y (bpush (t6 16777216 t (j + 1) x (bpush (bpush o 2) 6)) 15)) 7) 9)) 13)
    else (0, bnew) else (0, bnew)
  else (0, bnew) else (0, bnew) else (0, bnew)

def t23 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, j, o => (0, bnew)
  | n + 1, t, j, o =>
    if j < bsize t then
      let e := t0 t j;
      if e == 0 then (0, bnew)
      else if bget t j == 5 then
        if bget t e == 19 then ((e + 1) * 4 + 1, bpush (t5 (bpush (bpush (t6 16777216 t j e o) 7) 23)) 33)
        else if bget t e == 18 then t23 n t (e + 1) (bpush (t5 (bpush (t6 16777216 t j e (bpush (t5 (bpush o 32)) 23)) 33)) 34)
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)

def t33 (o : Buf) : Buf := bpush (bpush (bpush (bpush (bpush (bpush o 14) 1) 36) 1) 36) 0

def t34 (o : Buf) : Buf := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 5) 0) 0) 0) 0) 0) 0) 0) 0

def t31 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t0 t j;
  if j < bsize t then
    if e == 0 then (0, bnew)
    else if bget t e == 15 then
      let g := t0 t (e + 1);
      if e + 1 < bsize t then
        if g == 0 then (0, bnew)
        else if bget t g == 19 then
          if bget t j == 5 then
            if bget t (e + 1) == 5 then
              ((g + 1) * 4 + 3, bpush (t34 (bpush (bpush (bpush (t6 16777216 t (e + 1) g (bpush (t33 (bpush (bpush (bpush (t6 16777216 t j e (bpush (t5 (bpush (bpush (bpush (if f == 1 then o else bpush o 34) 32) 6) 6)) 22)) 7) 27) 6)) 22)) 7) 7) 23)) 33)
            else if t4 t (e + 1) g == 1 then
              ((g + 1) * 4 + 3, bpush (t6 16777216 t j e (bpush (t5 (bpush (if f == 1 then o else bpush o 34) 32)) 23)) 33)
            else (0, bnew)
          else if t4 t j e == 1 then
            if bget t (e + 1) == 5 then
              ((g + 1) * 4 + 3, bpush (t6 16777216 t (e + 1) g (bpush (t33 (bpush (if f == 1 then o else bpush o 34) 32)) 23)) 33)
            else if t4 t (e + 1) g == 1 then ((g + 1) * 4 + 2, if f == 1 then o else bpush o 34)
            else (0, bnew)
          else (0, bnew)
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)
  else (0, bnew)

def t7 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t0 t j;
  if j < bsize t then
    if e == 0 then (0, bnew)
    else if bget t j == 5 then if bget t e == 19 then
        ((e + 1) * 4 + 1, bpush (t6 16777216 t j e (bpush (t5 (bpush (if f == 1 then o else bpush o 34) 32)) 23)) 33)
      else t23 16777216 t j (bpush (bpush (if f == 1 then o else bpush o 34) 32) 6)
    else if t4 t j e == 1 then if bget t e == 19 then ((e + 1) * 4 + 2, if f == 1 then o else bpush o 34) else (0, bnew)
    else if bget t j == 14 then if bget t e == 19 then
        if t2 t j e == 1 then (0, bnew) else if t3 t j e == 1 then (0, bnew) else
        ((e + 1) * 4 + 2, bpush (t5 (bpush (t6 16777216 t j e (bpush (if f == 1 then o else bpush o 34) 2)) 9)) 13)
      else (0, bnew)
    else if bget t j == 6 then if f == 1 then t8 t j o else (0, bnew)
    else (0, bnew)
  else (0, bnew)

def t9 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, d, s, c, o => bnew
  | n + 1, t, i, d, s, c, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if c == 1 then
        if t3 t i e == 1 then
          if bget t e == 18 then
            if bget s d == 4 then
              let (q, o1) := t7 t (e + 1) 1 (bpush o 13);
              if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
            else if bget s d == 5 then
              let (q, o1) := t31 t (e + 1) 1 (bpush o 13);
              if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
            else bnew
          else bnew
        else if t2 t i e == 1 then bnew
        else if k == 18 then bnew
        else if k == 19 then bnew
        else if k == 15 then
          if bget s d == 4 then t9 n t e d (bset s d 5) 1 (bpush (t33 (bpush (bpush o 13) 2)) 9)
          else if bget s d == 5 then bnew
          else t9 n t e d s 1 (bpush o 15)
        else if k == 6 then t9 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else bpush s 0) 1 (bpush o 6)
        else if k == 7 then
          if bget s d == 0 then if d == 0 then bnew else t9 n t e (d - 1) (bset s d 0) 1 (bpush o 7) else bnew
        else t9 n t e d s 1 (t6 16777216 t i e o)
      else if t2 t i e == 1 then
        if bget s d == 1 then bnew else if bget s d == 3 then bnew else t9 n t e d (bset s d 4) 1 (bpush (t5 (bpush o 2)) 9)
      else if t3 t i e == 1 then bnew
      else if k == 18 then
        if bget s d == 1 then
          let (q, o1) := t7 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
        else if bget s d == 3 then
          let (q, o1) := t31 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
        else if bget s d == 2 then bnew
        else t9 n t e d s 0 (bpush o 18)
      else if k == 6 then t9 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else bpush s 0) 0 (bpush o 6)
      else if k == 7 then
        if bget s d == 1 then bnew else if bget s d == 3 then bnew else if d == 0 then bnew else t9 n t e (d - 1) (bset s d 0) 0 (bpush o 7)
      else if k == 1 then
        if d == 0 then if bget s 0 == 1 then bnew else if bget s 0 == 3 then bnew else t9 n t e 0 (bset s 0 0) 0 (bpush o 1) else bnew
      else t9 n t e d s 0 (t6 16777216 t i e o)
    else if c == 1 then bnew else if d == 0 then if bget s 0 == 1 then bnew else if bget s 0 == 3 then bnew else o else bnew

def t14 (u : Buf) (k : UInt64) (t : Buf) (j : UInt64) : UInt64 :=
  if bget u (k + 1) == bget t (j + 1) then if bget u (k + 2) == bget t (j + 2) then if bget u (k + 3) == bget t (j + 3) then if bget u (k + 4) == bget t (j + 4) then if bget u (k + 5) == bget t (j + 5) then if bget u (k + 6) == bget t (j + 6) then if bget u (k + 7) == bget t (j + 7) then if bget u (k + 8) == bget t (j + 8) then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0

def t13 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → UInt64
  | 0, u, k, id, t, j => 1
  | n + 1, u, k, id, t, j =>
    if k + 8 < bsize u then
      if bget u k == id then if t14 u k t j == 1 then 1 else t13 n u (k + 9) id t j else t13 n u (k + 9) id t j
    else 0

def t15 (u : Buf) (id : UInt64) (t : Buf) (j : UInt64) : Buf :=
  bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush u id) (bget t (j + 1))) (bget t (j + 2))) (bget t (j + 3))) (bget t (j + 4))) (bget t (j + 5))) (bget t (j + 6))) (bget t (j + 7))) (bget t (j + 8))

def t24 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 × Buf
  | 0, t, j, u, id => (0, bnew)
  | n + 1, t, j, u, id =>
    if j + 9 < bsize t then
      if bget t j == 5 then
        if t13 16777216 u 0 id t j == 1 then (0, bnew)
        else if bget t (j + 9) == 19 then (j + 10, t15 u id t j)
        else if bget t (j + 9) == 18 then t24 n t (j + 10) (t15 u id t j) id
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)

def t28 (t : Buf) (j k : UInt64) : UInt64 :=
  k + 2 + 16777216 * (bget t (j + 1) + 256 * bget t (j + 2) + 65536 * bget t (j + 3) + 16777216 * bget t (j + 4) + 1)

def t35 (t : Buf) (j : UInt64) : UInt64 :=
  if j < bsize t then if t0 t j == 0 then 0 else if bget t (t0 t j) == 15 then 1 else 0 else 0

def t26 (t : Buf) (j : UInt64) (u : Buf) (k : UInt64) : UInt64 × Buf :=
  let e := t0 t j;
  if j < bsize t then
    if e == 0 then (0, bnew)
    else if bget t e == 15 then
      let g := t0 t (e + 1);
      if e + 1 < bsize t then
        if g == 0 then (0, bnew)
        else if bget t g == 19 then
          if bget t j == 5 then
            if t13 16777216 u 0 k t j == 1 then (0, bnew)
            else if bget t (e + 1) == 5 then
              if t13 16777216 u 0 (k + 1) t (e + 1) == 1 then (0, bnew)
              else if t13 16777216 u 0 (t28 t j k) t (e + 1) == 1 then (0, bnew)
              else ((g + 1) * 4 + 1, t15 u (t28 t j k) t (e + 1))
            else if t4 t (e + 1) g == 1 then ((g + 1) * 4 + 1, t15 u k t j)
            else (0, bnew)
          else if t4 t j e == 1 then
            if bget t (e + 1) == 5 then
              if t13 16777216 u 0 (k + 1) t (e + 1) == 1 then (0, bnew) else ((g + 1) * 4 + 1, t15 u (k + 1) t (e + 1))
            else if t4 t (e + 1) g == 1 then ((g + 1) * 4 + 2, u)
            else (0, bnew)
          else (0, bnew)
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)
  else (0, bnew)

def t12 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, d, s, u, m, c => 0
  | n + 1, t, i, d, s, u, m, c =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then 0
      else if c == 1 then
        if t3 t i e == 1 then
          if bget t e == 18 then
            if t35 t (e + 1) == 1 then
              let (q, u1) := t26 t (e + 1) u (m + 1);
              if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d (if (q &&& 3) == 2 then 0 else m + 1)) u1 (m + 3) 0
            else if bget t (e + 1) == 5 then
              if e + 10 < bsize t then if bget t (e + 10) == 19 then
                t12 n t (e + 11) d (bset s d (m + 1)) (t15 u (m + 1) t (e + 1)) (m + 1) 0
              else
                let (q, u1) := t24 16777216 t (e + 1) u (m + 1);
                if q == 0 then 0 else t12 n t q d (bset s d (m + 1)) u1 (m + 1) 0
              else 0
            else
              let (q, o1) := t7 t (e + 1) 1 bnew;
              if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d 0) u (m + 1) 0
          else 0
        else t12 n t e d s u m 1
      else if t2 t i e == 1 then t12 n t e d s u m 1
      else if bget t i == 18 then
        if bget s d == 0 then t12 n t e d s u m 0
        else if t35 t e == 1 then
          let (q, u1) := t26 t e u (bget s d);
          if q == 0 then 0 else t12 n t (q >>> 2) d (if (q &&& 3) == 2 then bset s d 0 else s) u1 m 0
        else if bget t e == 5 then
          if e + 9 < bsize t then if bget t (e + 9) == 19 then
            if t13 16777216 u 0 (bget s d) t e == 1 then 0
            else t12 n t (e + 10) d s (t15 u (bget s d) t e) m 0
          else
            let (q, u1) := t24 16777216 t e u (bget s d);
            if q == 0 then 0 else t12 n t q d s u1 m 0
          else 0
        else
          let (q, o1) := t7 t e 0 bnew;
          if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d 0) u m 0
      else if bget t i == 6 then t12 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else bpush s 0) u m 0
      else if bget t i == 7 then if d == 0 then 0 else t12 n t e (d - 1) s u m 0
      else if bget t i == 1 then t12 n t e 0 (bset s 0 0) u m 0
      else t12 n t e d s u m 0
    else 1

def t11 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if t2 t i (t0 t i) == 1 then 0 else t11 n t (t0 t i) else 1

def t22 (t : Buf) (j : UInt64) : UInt64 :=
  if bget t j == 9 then if bget t (j + 1) == 30 then if bget t (j + 2) == 31 then 1
    else 0 else if bget t (j + 1) == 6 then if bget t (j + 2) == 30 then if bget t (j + 3) == 31 then if bget t (j + 4) == 7 then 1
    else 0 else 0 else 0 else 0 else 0

def t21 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0
      else if bget t i == 2 then
        if t0 t i < bsize t then if bget t (t0 t i) == 14 then if t0 t (t0 t i) == 0 then 0
          else if t22 t (t0 t (t0 t i)) == 1 then 0 else t21 n t (t0 t i)
        else t21 n t (t0 t i) else t21 n t (t0 t i)
      else t21 n t (t0 t i)
    else 1

def t20 (t : Buf) : Buf :=
  if t21 16777216 t 0 == 0 then bnew else
  if bsize t < 16777216 then
    if t11 16777216 t 0 == 1 then t else
    if t12 16777216 t 0 0 (bpush bnew 0) bnew 0 0 == 0 then bnew else
    let o := t9 16777216 t 0 0 (bpush bnew 0) 0 bnew;
    if bsize o < 16777216 then o else bnew
  else bnew

def t19 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if 47 < bget t i then if bget t i < 52 then 2 else t19 n t (t0 t i) else t19 n t (t0 t i) else 1

def t17 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, a, e, b => 0
  | n + 1, t, a, e, b => if a < e then if b < bsize t then if bget t a == bget t b then t17 n t (a + 1) e (b + 1) else 0 else 0 else 1

def t18 (s : Buf) (d v : UInt64) : Buf := if d < bsize s then bset s d v else bpush s v

def t16 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, ph, s, d, o => bnew
  | n + 1, t, i, ph, s, d, o =>
    if i < bsize t then
      let k := bget t i;
      if k == 48 then
        if ph == 0 then if i + 1 < bsize t then if t0 t (i + 1) == 0 then bnew
          else t16 n t (t0 t (i + 1)) 0 (t18 s d (i + 1)) (d + 1) o else bnew else bnew
      else if k == 50 then if ph == 0 then t16 n t (i + 1) 0 (t18 s d 0) (d + 1) o else bnew
      else if k == 49 then
        if i + 1 < bsize t then if t0 t (i + 1) == 0 then bnew else if 0 < d then
          let a := bget s (d - 1);
          if 0 < a then
            if t0 t (i + 1) - (i + 1) == t0 t a - a then
              if t17 16777216 t a (t0 t a) (i + 1) == 1 then t16 n t (t0 t (i + 1)) 2 s (d - 1) o else bnew
            else bnew
          else bnew
        else bnew else bnew
      else if k == 51 then if 0 < d then if bget s (d - 1) == 0 then t16 n t (i + 1) 2 s (d - 1) o else bnew else bnew
      else if ph == 2 then bnew
      else if t0 t i == 0 then bnew else t16 n t (t0 t i) 1 s d (t6 16777216 t i (t0 t i) o)
    else o

def t10 (t : Buf) : Buf :=
  if bsize t < 16777216 then
    if t19 16777216 t 0 == 1 then t20 t
    else if t19 16777216 t 0 == 2 then t20 (t16 16777216 t 0 0 bnew 0 bnew)
    else bnew
  else bnew

end C
