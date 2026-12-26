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
positions in `s` (depth `d`, 0 = unnamed section; `t18` sets an entry; `t17` compares names; `b` = 1: the next word `w` is `def`, a marker
or the end, as it must be after a `section` / `end` between definitions).  `t30` then removes the
pipeline sugar (`PipeSpec.pipe`, Nano/Lexer/PipeSpec.lean): `f a <| x` and `f a $ x` (token 52) become `f a (x)`, `x |> f a`
(token 53) becomes `f a (x)`; `t40` finds whether there is such a token (no: the tokens pass unchanged, no allocation), `t34`
is the pass (`t31` a token's class, `t36` the end of a term, `t33`/`t32` move the function part of a `|>` in front of its
argument by three reversals in place).  `t20` is the match desugaring.
`t12` first rejects a match with two literal arms of the same value (`DsSpec.dupOk`): each open match (per depth, `s`)
has an id; the literals seen are appended to `u` as (id, 8 value words), `t13`/`t14` look one up, `t15` adds one.
`t10` = `t54` after `t58` after the match desugaring `t50`.  `t58` (`DsSpec.swap`): a fuel loop whose step clause
`| n + 1, … => …` comes first gets its two clauses exchanged.  `a` = 1 after a `→` until the next `|` (that `|` starts
the first clause of a loop); `t56` finds the next `|` or `def`; `t55`: no loop has its step clause first (the tokens
pass unchanged, no allocation).  `t54`: the wildcards of a fuel clause (`DsSpec.wild`).  Between a clause's `|`
and its `=>` (`p` = 1) the `j`-th `_` becomes the identifier of `j + 2` dollar signs (`t52` writes them), so that
`| 0, _, _, a => a` has distinct binders; `t51`: no `_` at all (the tokens pass unchanged, no allocation). -/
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
      let w := if i + 1 < bsize t then bget t (i + 1) else 1;
      let b := if w == 1 then w else if 47 < w then if w < 52 then 1 else 0 else 0;
      if k == 48 then
        if ph == 0 then if i + 1 < bsize t then if t0 t (i + 1) == 0 then bnew
          else t16 n t (t0 t (i + 1)) 0 (t18 s d (i + 1)) (d + 1) o else bnew else bnew
      else if k == 50 then
        if ph == 0 then t16 n t (i + 1) 0 (t18 s d 0) (d + 1) o
        else if ph == 1 then if b == 1 then t16 n t (i + 1) 1 (t18 s d 0) (d + 1) o else bnew
        else bnew
      else if k == 49 then
        if i + 1 < bsize t then if t0 t (i + 1) == 0 then bnew else if 0 < d then
          let a := bget s (d - 1);
          if 0 < a then
            if t0 t (i + 1) - (i + 1) == t0 t a - a then
              if t17 16777216 t a (t0 t a) (i + 1) == 1 then t16 n t (t0 t (i + 1)) 2 s (d - 1) o else bnew
            else bnew
          else bnew
        else bnew else bnew
      else if k == 51 then if 0 < d then if bget s (d - 1) == 0 then
          if ph == 1 then if b == 1 then t16 n t (i + 1) 1 s (d - 1) o else bnew
          else t16 n t (i + 1) 2 s (d - 1) o
        else bnew else bnew
      else if ph == 2 then bnew
      else if t0 t i == 0 then bnew else t16 n t (t0 t i) 1 s d (t6 16777216 t i (t0 t i) o)
    else o

-- the class of the token [i, e) (PipeSpec.cls)
def t31 (t : Buf) (i e : UInt64) : UInt64 :=
  let k := bget t i;
  if k == 5 then 0
  else if k == 14 then (if t2 t i e == 1 then 7 else if t3 t i e == 1 then 6 else 0)
  else if k == 6 then 2
  else if k == 7 then 3
  else if k == 52 then 4
  else if k == 53 then 5
  else if k == 30 then 0
  else if k == 31 then 0
  else if k == 39 then 0
  else if k == 40 then 0
  else if k == 41 then 0
  else if k == 42 then 0
  else if k == 43 then 0
  else if k == 44 then 0
  else if k == 45 then 0
  else if k == 46 then 0
  else if k == 47 then 0
  else if k == 10 then 1
  else if k == 11 then 1
  else if k == 12 then 1
  else if k == 22 then 1
  else if k == 24 then 1
  else if k == 25 then 1
  else if k == 26 then 1
  else if k == 27 then 1
  else if k == 28 then 1
  else if k == 29 then 1
  else if k == 13 then 6
  else if k == 15 then 6
  else if k == 18 then 6
  else if k == 34 then 6
  else if k == 1 then 6
  else if k == 9 then 7
  else if k == 19 then 7
  else if k == 32 then 7
  else if k == 2 then 7
  else if k == 33 then 7
  else 8

-- the words [a, b) of o reversed
def t32 : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, o, a, b => o
  | n + 1, o, a, b =>
    if a + 1 < b then
      let x := bget o a;
      let y := bget o (b - 1);
      t32 n (bset (bset o a y) (b - 1) x) (a + 1) (b - 1)
    else o

-- o = P E G with E from b, G from m: P G ( E )
def t33 (o : Buf) (b m : UInt64) : Buf :=
  let z := bsize o + 1;
  bpush (t32 33554432 (t32 33554432 (t32 33554432 (bpush o 6) b m) m z) b z) 7

-- the state after an atom (PipeSpec.atomSt)
def t35 (q : UInt64) : UInt64 := if q == 0 then 1 else if q == 3 then 4 else q

-- 1: the term of this level may end here (PipeSpec.fin is some)
def t37 (c q : UInt64) : UInt64 :=
  if q == 4 then 1 else if q == 3 then 0 else if c == 0 then 1 else if q == 1 then 1 else if q == 2 then 1 else 0

def t38 : Nat → UInt64 → Buf → Buf
  | 0, c, o => o
  | n + 1, c, o => if 0 < c then t38 n (c - 1) (bpush o 7) else o

-- the term of this level ended (PipeSpec.fin)
def t36 (o : Buf) (b m c q : UInt64) : Buf := if q == 4 then t33 o b m else t38 33554432 c o

-- the pipeline pass (PipeSpec.go): o the output; of the level being read b = where its term starts in o, m = where the
-- term's part after a `|>` starts, c = the `)`s owed, q = its state; the levels around it are in s, 5 words each
-- (b, m, c, q, the entry of the level around it), p = the entry of the level around this one (0: none)
def t34 : Nat → Buf → UInt64 → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf
  | 0, t, i, o, s, p, b, m, c, q => bnew
  | n + 1, t, i, o, s, p, b, m, c, q =>
    if i < bsize t then
      let e := t0 t i;
      let k := t31 t i e;
      if e == 0 then bnew
      else if k == 0 then t34 n t e (t6 16777216 t i e o) s p b m c (t35 q)
      else if k == 1 then
        if q == 3 then bnew else if q == 4 then bnew
        else t34 n t e (t6 16777216 t i e o) s p b m c (if q == 5 then 5 else 2)
      else if k == 2 then
        let z := bsize o + 1;
        let y := bsize s;
        t34 n t e (bpush o 6) (bpush (bpush (bpush (bpush (bpush s b) m) c) q) p) y z z 0 0
      else if k == 3 then
        if p == 0 then bnew
        else if t37 c q == 1 then
          t34 n t e (bpush (t36 o b m c q) 7) s (bget s (p + 4)) (bget s p) (bget s (p + 1)) (bget s (p + 2)) (t35 (bget s (p + 3)))
        else bnew
      else if k == 4 then
        if q == 1 then t34 n t e (bpush o 6) s p b m (c + 1) 0 else bnew
      else if k == 5 then
        if c == 0 then
          if q == 4 then
            let z := bsize o + 2;
            t34 n t e (t33 o b m) s p b z 0 3
          else if q == 1 then
            let z := bsize o;
            t34 n t e o s p b z 0 3
          else if q == 2 then
            let z := bsize o;
            t34 n t e o s p b z 0 3
          else bnew
        else bnew
      else if k == 6 then
        if t37 c q == 1 then
          let o1 := t6 16777216 t i e (t36 o b m c q);
          let z := bsize o1;
          t34 n t e o1 s p z z 0 0
        else bnew
      else if c == 0 then
        if q == 3 then bnew else if q == 4 then bnew
        else if k == 7 then
          let o1 := t6 16777216 t i e o;
          let z := bsize o1;
          t34 n t e o1 s p z z 0 0
        else t34 n t e (t6 16777216 t i e o) s p b m 0 5
      else bnew
    else if p == 0 then if t37 c q == 1 then t36 o b m c q else bnew else bnew

-- 1: no pipeline token (52, 53), 2: there is one, 0: a malformed token before one
def t40 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if bget t i == 52 then 2 else if bget t i == 53 then 2 else t40 n t (t0 t i) else 1

-- the pipeline sugar (PipeSpec.pipe)
def t30 (t : Buf) : Buf :=
  if t40 16777216 t 0 == 1 then t
  else if t40 16777216 t 0 == 2 then
    let o := t34 16777216 t 0 bnew (bpush bnew 0) 0 0 0 0 0;
    if bsize o < 16777216 then o else bnew
  else bnew

def t50 (t : Buf) : Buf :=
  if bsize t < 16777216 then
    if t19 16777216 t 0 == 1 then t20 (t30 t)
    else if t19 16777216 t 0 == 2 then t20 (t30 (t16 16777216 t 0 0 bnew 0 bnew))
    else bnew
  else bnew

def t51 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if t4 t i (t0 t i) == 1 then 0 else t51 n t (t0 t i) else 1

def t52 : Nat → UInt64 → Buf → Buf
  | 0, j, o => o
  | n + 1, j, o => if j == 0 then o else t52 n (j - 1) (bpush (bpush o 1) 36)

def t53 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, j, o => bnew
  | n + 1, t, i, p, j, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if k == 18 then t53 n t e 1 0 (bpush o 18)
      else if k == 19 then t53 n t e 0 0 (bpush o 19)
      else if p == 1 then
        if t4 t i e == 1 then t53 n t e 1 (j + 1) (bpush (t52 16777216 (j + 2) (bpush o 14)) 0)
        else t53 n t e p j (t6 16777216 t i e o)
      else t53 n t e p j (t6 16777216 t i e o)
    else o

def t54 (t : Buf) : Buf :=
  if t51 16777216 t 0 == 1 then t else
  let o := t53 16777216 t 0 0 0 bnew;
  if bsize o < 16777216 then o else bnew

def t55 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => 0
  | n + 1, t, i, a =>
    if i < bsize t then
      if t0 t i == 0 then 0
      else if bget t i == 18 then
        if a == 1 then if bget t (t0 t i) == 14 then 0 else t55 n t (t0 t i) 0 else t55 n t (t0 t i) 0
      else if bget t i == 17 then t55 n t (t0 t i) 1
      else t55 n t (t0 t i) a
    else 1

def t56 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0 else if bget t i == 18 then i else if bget t i == 1 then i else t56 n t (t0 t i)
    else i

def t57 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, a, o => bnew
  | n + 1, t, i, a, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if k == 18 then
        if a == 1 then
          if bget t e == 14 then
            let b := t56 16777216 t e;
            if b == 0 then bnew else if b < bsize t then if bget t b == 18 then
              let c := t56 16777216 t (b + 1);
              if c == 0 then bnew
              else t57 n t c 0 (t6 16777216 t e b (bpush (t6 16777216 t (b + 1) c (bpush o 18)) 18))
            else bnew else bnew
          else t57 n t e 0 (bpush o 18)
        else t57 n t e 0 (bpush o 18)
      else if k == 17 then t57 n t e 1 (bpush o 17)
      else t57 n t e a (t6 16777216 t i e o)
    else o

def t58 (t : Buf) : Buf := if t55 16777216 t 0 0 == 1 then t else t57 16777216 t 0 0 bnew

def t10 (t : Buf) : Buf := t54 (t58 (t50 t))

end C
