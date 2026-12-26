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
has an id; the literals seen are appended to `u` as (id, 8 value words), `t13`/`t14` look one up, `t15` adds one. -/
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
      ((y + 2) * 4 + 2, bpush (t5 (bpush (bpush (t6 16777216 t (x + 1) y (bpush (t6 16777216 t (j + 1) x (bpush (bpush o 2) 6)) 15)) 7) 9)) 13)
    else (0, bnew) else (0, bnew)
  else (0, bnew) else (0, bnew) else (0, bnew)

def t7 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t0 t j;
  if j < bsize t then
    if e == 0 then (0, bnew)
    else if bget t j == 5 then if bget t e == 19 then
        ((e + 1) * 4 + 1, bpush (t6 16777216 t j e (bpush (t5 (bpush (if f == 1 then o else bpush o 34) 32)) 23)) 33)
      else (0, bnew)
    else if t4 t j e == 1 then if bget t e == 19 then ((e + 1) * 4 + 2, if f == 1 then o else bpush o 34) else (0, bnew)
    else if bget t j == 14 then if bget t e == 19 then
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
            let (q, o1) := t7 t (e + 1) 1 (bpush o 13);
            if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
          else bnew
        else if t2 t i e == 1 then bnew
        else if k == 18 then bnew
        else if k == 19 then bnew
        else t9 n t e d s 1 (t6 16777216 t i e o)
      else if t2 t i e == 1 then
        if bget s d == 1 then bnew else t9 n t e d s 1 (bpush (t5 (bpush o 2)) 9)
      else if t3 t i e == 1 then bnew
      else if k == 18 then
        if bget s d == 1 then
          let (q, o1) := t7 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
        else if bget s d == 2 then bnew
        else t9 n t e d s 0 (bpush o 18)
      else if k == 6 then t9 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else bpush s 0) 0 (bpush o 6)
      else if k == 7 then
        if bget s d == 1 then bnew else if d == 0 then bnew else t9 n t e (d - 1) (bset s d 0) 0 (bpush o 7)
      else if k == 1 then
        if d == 0 then if bget s 0 == 1 then bnew else t9 n t e 0 (bset s 0 0) 0 (bpush o 1) else bnew
      else t9 n t e d s 0 (t6 16777216 t i e o)
    else if c == 1 then bnew else if d == 0 then if bget s 0 == 1 then bnew else o else bnew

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

def t12 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, d, s, u, m, c => 0
  | n + 1, t, i, d, s, u, m, c =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then 0
      else if c == 1 then
        if t3 t i e == 1 then
          if bget t e == 18 then
            if bget t (e + 1) == 5 then
              if e + 10 < bsize t then if bget t (e + 10) == 19 then
                t12 n t (e + 11) d (bset s d (m + 1)) (t15 u (m + 1) t (e + 1)) (m + 1) 0
              else 0 else 0
            else
              let (q, o1) := t7 t (e + 1) 1 bnew;
              if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d 0) u (m + 1) 0
          else 0
        else t12 n t e d s u m 1
      else if t2 t i e == 1 then t12 n t e d s u m 1
      else if bget t i == 18 then
        if bget s d == 0 then t12 n t e d s u m 0
        else if bget t e == 5 then
          if e + 9 < bsize t then if bget t (e + 9) == 19 then
            if t13 16777216 u 0 (bget s d) t e == 1 then 0
            else t12 n t (e + 10) d s (t15 u (bget s d) t e) m 0
          else 0 else 0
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


/-! The CONDITION stage (`t41`; specification `DsSpec.cmpDs`): `>` `>=` `<=` `!=` `&&` `||` `!` and `( c )` in an `if`
condition become `<` / `==` tests and 0/1 values (DsSpec.lean explains the rewrite).  `t32` is the rewrite, one token per
step: the stack `s` (top at `d`) holds DsSpec.cgo's cells, `o` the output; `t23` classifies the condition or parenthesis
ahead (`DsSpec.scan`), `t28` pops finished elements (mode 0) / or-chain elements (mode 1), `t38` ends a condition.
`t27`: nothing to rewrite, the tokens pass unchanged (no allocation).  Small helpers share a def through a selector
(`t25 j`: token classes, `t31 j`: emitted words and the stack push), because the x86-64 self-host source (C + JX86) is
at nano's 512-def limit. -/

def t24 (n g w l o q : UInt64) : UInt64 :=
  if q == 1 then 0 else if o == 1 then 4 else if l == 1 then 3 else if 1 < n then 3
  else if n == 1 then if g == 1 then 2 else if w == 1 then 3 else 1 else 0

def t25 (j k : UInt64) : UInt64 :=
  if j == 0 then (if k == 20 then 1 else if k == 23 then 1 else if 51 < k then if k < 56 then 1 else 0 else 0)
  else if j == 1 then
    (if k == 5 then 1 else if k == 14 then 1 else if k == 22 then 1
     else if 9 < k then if k < 13 then 1 else if 23 < k then if k < 32 then 1 else if 38 < k then if k < 48 then 1 else 0 else 0 else 0
     else 0)
  else if j == 2 then (if 52 < k then if k < 56 then 1 else 0 else 0)
  else if j == 3 then (if k == 52 then 1 else if k == 54 then 1 else 0)
  else if j == 4 then (if k == 23 then 23 else if k == 55 then 23 else 20)
  else if j == 5 then (if k == 56 then 1 else if k == 57 then 1 else if k == 7 then 1 else if k == 33 then 1 else 0)
  else (if k == 7 then 1 else if k == 33 then 1 else 0)

def t23 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, d, n, g, w, l, o, q => 0
  | m + 1, t, i, d, n, g, w, l, o, q =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then t24 n g w l o q
      else if k == 6 then t23 m t e (d + 1) n g w l o q
      else if k == 7 then if d == 0 then t24 n g w l o q else t23 m t e (d - 1) n g w l o q
      else if d == 0 then
        if k == 33 then t24 n g w l o q
        else if t25 0 k == 1 then t23 m t e d (n + 1) (if k == 52 then 1 else g) (if t25 2 k == 1 then 1 else w) l o q
        else if k == 56 then t23 m t e d n g w 1 o q
        else if k == 58 then t23 m t e d n g w 1 o q
        else if k == 57 then t23 m t e d n g w 1 1 q
        else if k == 32 then t23 m t e d n g w l o 1
        else t23 m t e d n g w l o q
      else t23 m t e d n g w l o q
    else t24 n g w l o q

def t27 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0
      else if bget t i == 32 then if t23 16777216 t (t0 t i) 0 0 0 0 0 0 0 == 1 then t27 n t (t0 t i) else 0
      else if 51 < bget t i then if bget t i < 59 then 0 else t27 n t (t0 t i)
      else t27 n t (t0 t i)
    else 1

def t31 (j : UInt64) (o : Buf) (a b : UInt64) : Buf :=
  if j == 0 then bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 5) a) b) b) b) b) b) b) b
  else if j == 1 then
    bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 22) 5) 255) 255) 255) 255) 255) 255) 255) 255
  else if j == 2 then
    bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 23) 5) 1) 0) 0) 0) 0) 0) 0) 0) 33
  else if a + 1 < bsize o then bset o (a + 1) b else bpush o b

def t28 : Nat → UInt64 → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, j, s, d, o => (d, o)
  | n + 1, j, s, d, o =>
    if j == 0 then
      if bget s d == 10 then t28 n 0 s (d - 1) (bpush (t31 0 (bpush o 34) 0 0) 7)
      else if bget s d == 11 then t28 n 0 s (d - 1) (bpush o 7)
      else (d, o)
    else if bget s d == 12 then t28 n j s (d - 1) (bpush o 7) else (d, o)

def t38 (s : Buf) (d k : UInt64) (o : Buf) : UInt64 × Buf :=
  if bget s d == 13 then if k == 33 then (d, t31 2 o 0 0) else (0, o)
  else if bget s d == 15 then
    if k == 7 then
      if bget s (d - 1) == 10 then (d, t31 2 o 0 0)
      else if bget s (d - 1) == 11 then (d, bpush (t31 0 (t31 2 o 0 0) 0 0) 34)
      else (0, o)
    else (0, o)
  else (0, o)

def t42 (s : Buf) (d k : UInt64) (o : Buf) : UInt64 × Buf :=
  let (d1, o1) := t28 67108864 0 s d (t31 0 o 1 0);
  if bget s d1 == 12 then
    let (d2, o2) := t28 67108864 1 s d1 (t31 0 (bpush (t31 0 (t31 2 o1 0 0) 1 0) 34) 0 0);
    t38 s d2 k o2
  else t38 s d1 k o1

def t44 (c : UInt64) (o : Buf) : Buf :=
  let o1 := if ((c - 6) &&& 1) == 1 then t31 1 (bpush o 7) 0 0 else bpush o 7;
  if 7 < c then bpush (t31 0 (bpush o1 33) 0 0) 34 else bpush o1 33

def t32 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, t, i, d, s, o => bnew
  | n + 1, t, i, d, s, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      let c := bget s d;
      if e == 0 then bnew
      else if c == 0 then
        if k == 6 then t32 n t e (d + 1) (t31 3 s d 0) (bpush o 6)
        else if k == 7 then if d == 0 then bnew else t32 n t e (d - 1) s (bpush o 7)
        else if k == 32 then
          let q := t23 16777216 t e 0 0 0 0 0 0 0;
          if q == 1 then t32 n t e d s (bpush o 32)
          else if q == 2 then t32 n t e (d + 2) (t31 3 (t31 3 s d 14) (d + 1) 3) (bpush o 32)
          else if q == 4 then t32 n t e (d + 3) (t31 3 (t31 3 (t31 3 s d 13) (d + 1) 12) (d + 2) 1) (bpush (bpush (bpush o 32) 6) 32)
          else t32 n t e (d + 2) (t31 3 (t31 3 s d 13) (d + 1) 1) (bpush o 32)
        else if 51 < k then if k < 59 then bnew else t32 n t e d s (t6 16777216 t i e o)
        else t32 n t e d s (t6 16777216 t i e o)
      else if c < 3 then
        if k == 58 then t32 n t e d (bset s d (3 - c)) o
        else if k == 6 then
          let q := t23 16777216 t e 0 0 0 0 0 0 0;
          if q == 0 then t32 n t e (d + 1) (t31 3 (bset s d (c + 3)) d 0) (bpush (bpush (bpush (bpush o 6) 32) 6) 6)
          else if q == 4 then
            t32 n t e (d + 3) (t31 3 (t31 3 (t31 3 (bset s d (c + 9)) d 15) (d + 1) 12) (d + 2) 1) (bpush (bpush (bpush (bpush o 6) 32) 6) 32)
          else t32 n t e (d + 2) (t31 3 (t31 3 (bset s d (c + 9)) d 15) (d + 1) 1) (bpush (bpush o 6) 32)
        else if t25 1 k == 1 then t32 n t e d (bset s d (c + 3)) (t6 16777216 t i e (bpush (bpush (bpush o 6) 32) 6))
        else bnew
      else if c == 3 then
        if k == 6 then t32 n t e (d + 1) (t31 3 (bset s d 4) d 0) (bpush (bpush o 6) 6)
        else if t25 1 k == 1 then t32 n t e d (bset s d 4) (t6 16777216 t i e (bpush o 6))
        else bnew
      else if c < 6 then
        if k == 6 then t32 n t e (d + 1) (t31 3 s d 0) (bpush o 6)
        else if t25 1 k == 1 then t32 n t e d s (t6 16777216 t i e o)
        else if t25 0 k == 1 then
          t32 n t e d (bset s d (6 + 2 * ((c - 4 + t25 2 k) &&& 1) + t25 3 k))
            (bpush (bpush (if t25 3 k == 1 then t31 1 (bpush o 7) 0 0 else bpush o 7) (t25 4 k)) 6)
        else bnew
      else if c < 10 then
        if k == 6 then t32 n t e (d + 1) (t31 3 s d 0) (bpush o 6)
        else if t25 1 k == 1 then t32 n t e d s (t6 16777216 t i e o)
        else if t25 5 k == 1 then
          if bget s (d - 1) == 14 then
            if k == 33 then if c < 8 then t32 n t e (d - 2) s (bpush (if c == 7 then t31 1 (bpush o 7) 0 0 else bpush o 7) 33) else bnew
            else bnew
          else t32 n t i d (bset s d (((c - 6) >>> 1) + 10)) (t44 c o)
        else bnew
      else if c < 12 then
        if k == 56 then t32 n t e (d + 1) (t31 3 s d 1) o
        else if k == 57 then
          let (d1, o1) := t28 67108864 0 s d (t31 0 o 1 0);
          if bget s d1 == 12 then t32 n t e (d1 + 2) (t31 3 (t31 3 s d1 12) (d1 + 1) 1) (bpush (bpush (bpush (t31 0 (t31 2 o1 0 0) 1 0) 34) 6) 32)
          else bnew
        else if t25 6 k == 1 then
          let (q, o1) := t42 s d k o;
          if q == 0 then bnew else t32 n t e (q - 1) s o1
        else bnew
      else bnew
    else if d == 0 then if bget s 0 == 0 then o else bnew else bnew

def t41 (t : Buf) : Buf :=
  if t27 16777216 t 0 == 1 then t
  else
    let o := t32 33554432 t 0 0 (bpush bnew 0) bnew;
    if bsize o < 16777216 then o else bnew

def t10 (t : Buf) : Buf :=
  if bsize t < 16777216 then
    if t19 16777216 t 0 == 1 then t20 (t41 t)
    else if t19 16777216 t 0 == 2 then t20 (t41 (t16 16777216 t 0 0 bnew 0 bnew))
    else bnew
  else bnew

end C
