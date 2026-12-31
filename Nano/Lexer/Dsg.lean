/- Nano/Lexer: the MATCH DESUGAR stage `t10` between the lexer (`s10`) and the parser (`y16`) (exp-syntax,
Testing/notes/SYNTAX_EXP.md §2; specification: `DsSpec.ds`, Nano/Lexer/DsSpec.lean).
Token words in, token words out (or the EMPTY Buf: reject).  `match E with | 3 => a | 7 => b | y => c` becomes
`let μ := E; if 3 == μ then a else if 7 == μ then b else let y := μ; c` (μ = the identifier spelled `$`, not a Lean
name); `| _ =>` becomes `else`; a first arm `| (x, y) =>` becomes `let (x, y) := μ;`.  `match` and `with` are the
identifiers with those spellings (Lean keywords).  Per paren depth d one cell: 0 no match, 1 a match still needing a
catch-all arm, 2 a match with its catch-all arm.  A match ends at the `)` of its depth, at the next `def` or at the end;
it must have its catch-all arm by then.  `|` at a depth whose cell is 1 is an arm, 2 is rejected, 0 is copied.
A text with no `match` or `with` token (`t11`) is passed through unchanged, without allocating (same memory as
before); the output of a desugared text must have none either (`t11` again), so none reaches the parser as a name.
`t50` first checks the scope frame (`DsSpec.frame`): `t19` finds whether a scope marker (48-51) occurs (no: the
tokens pass unchanged, no allocation); then `t16` copies the tokens between the markers, with the open scopes' name
positions in `s` (depth `d`, 0 = unnamed section; `t18` sets an entry; `t17` compares names; `b` = 1: the next word `w` is `def`, a marker
or the end, as it must be after a `section` / `end` between definitions).  `t30` then removes the
pipeline sugar (`PipeSpec.pipe`, Nano/Lexer/PipeSpec.lean): `f a <| x` and `f a $ x` (token 52) become `f a (x)`, `x |> f a`
(token 53) becomes `f a (x)`; `t40` finds whether there is such a token (no: the tokens pass unchanged, no allocation), `t34`
is the pass (`t31` a token's class, `t36` the end of a term, `t33`/`t32` move the function part of a `|>` in front of its
argument by three reversals in place).  `t20` is the match desugaring.
`t12` first rejects a match with two literal arms of the same value (`DsSpec.dupOk`): each open match (per depth, `s`)
has an id; the literals seen are appended to `u` as (id, 8 value words), `t13`/`t14` look one up, `t15` adds one.
`r`: a list for the arms' code, of which this pass needs only the answer.
An or-pattern of literals `| 3 | 7 | 9 =>` becomes `if (if 3 == μ then μ else if 7 == μ then μ else 9) == μ then`
(`t60`, from the first literal; `DsSpec.lits`, `orCode`); `t61` is its part of the `t12` check (each literal is looked up
and added).
Two scrutinees `match E , F with | p , q => …` (`DsSpec.pat2`, `armCode2`): while a scrutinee is read its depth's cell is
4 (one scrutinee) or 5 (two), `(`/`)` inside it open and close cells, a `,` at cell 4 emits `; let μ' :=` (`t65`: μ' is
`$$`); `t64` is an arm's patterns and code (cell 3: open, 2: closed; `t91`: the end of the nested test of `p , q`, `t90`: the numeral 1); `t62` is its part of the `t12` check
(`DsSpec.add2`; `t63`: the key of a pair of literals; `t67`: a `,` follows the arm's first token).
`t10` = `t80` after `t54` after `t58` after `t50` (frame, operator forms `t97`, then `t128`: definition forms, counter, pipeline, conditions, match).  `t58` (`DsSpec.swap`): a fuel loop whose step clause
`| n + 1, … => …` comes first gets its two clauses exchanged.  `a` = 1 after a `→` until the next `|` (that `|` starts
the first clause of a loop); `t56` finds the next `|` or `def`; `t55`: no loop has its step clause first (the tokens
pass unchanged, no allocation).  `t54`: the wildcards of a fuel clause (`DsSpec.wild`).  Between a clause's `|`
and its `=>` (`p` = 1) the `j`-th `_` becomes the identifier of `j + 2` dollar signs (`t52` writes them), so that
`| 0, _, _, a => a` has distinct binders; `t51`: no `_` at all (the tokens pass unchanged, no allocation).
`t80` (`DsSpec.holes`, last) reads the `_` left: where a binder stands (`p` = 1: from `let` to `:=`, in a def's header
after its name, from `|` to `=>`) it becomes the identifier `#` (not a Lean name; as long as `_`, so it is written in
place), anywhere else the text is rejected. -/
import Nano.Main.Chain
import Nano.Lexer.NameC
set_option linter.unusedVariables false
namespace C

-- `bpush` once for the stages `t…`: written out at every use it is 48 bytes (Testing/notes/SHRINK.md)
def t26 (o : Buf) (a : UInt64) : Buf := bpush o a
attribute [reducible] t26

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

def t5 (o : Buf) : Buf := t26 (t26 (t26 (t26 o 14) 1) 36) 0

def t6 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, o => o
  | n + 1, t, a, b, o => if a < b then t6 n t (a + 1) b (t26 o (bget t a)) else o

def t8 (t : Buf) (j : UInt64) (o : Buf) : UInt64 × Buf :=
  let x := t0 t (j + 1);
  if bget t (j + 1) == 14 then if x == 0 then (0, bnew) else if bget t x == 15 then if bget t (x + 1) == 14 then
    let y := t0 t (x + 1);
    if y == 0 then (0, bnew) else if bget t y == 7 then if bget t (y + 1) == 19 then
      if t2 t (j + 1) x == 1 then (0, bnew) else if t3 t (j + 1) x == 1 then (0, bnew)
      else if t2 t (x + 1) y == 1 then (0, bnew) else if t3 t (x + 1) y == 1 then (0, bnew) else
      ((y + 2) * 4 + 2, t26 (t5 (t26 (t26 (t6 16777216 t (x + 1) y (t26 (t6 16777216 t (j + 1) x (t26 (t26 o 2) 6)) 15)) 7) 9)) 13)
    else (0, bnew) else (0, bnew)
  else (0, bnew) else (0, bnew) else (0, bnew)

def t60 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, j, o => (0, bnew)
  | n + 1, t, j, o =>
    if j < bsize t then
      let e := t0 t j;
      if e == 0 then (0, bnew)
      else if bget t j == 5 then
        if bget t e == 19 then ((e + 1) * 4 + 1, t26 (t5 (t26 (t26 (t6 16777216 t j e o) 7) 23)) 33)
        else if bget t e == 18 then t60 n t (e + 1) (t26 (t5 (t26 (t5 (t26 (t6 16777216 t j e (t26 o 32)) 23)) 33)) 34)
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)

def t65 (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 o 14) 1) 36) 1) 36) 0

def t66 (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 5) 0) 0) 0) 0) 0) 0) 0) 0

def t90 (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 5) 1) 0) 0) 0) 0) 0) 0) 0

def t91 (o : Buf) : Buf := t26 (t90 (t26 (t26 (t66 (t26 (t26 (t66 (t26 (t90 (t26 o 33)) 34)) 7) 34)) 7) 23)) 33

def t64 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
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
              ((g + 1) * 4 + 3, t91 (t65 (t26 (t6 16777216 t (e + 1) g (t26 (t26 (t26 (t5 (t26 (t6 16777216 t j e (t26 (t26 (t26 (if f == 1 then o else t26 o 34) 32) 6) 32)) 23)) 33) 6) 32)) 23)))
            else if t4 t (e + 1) g == 1 then
              ((g + 1) * 4 + 3, t26 (t5 (t26 (t6 16777216 t j e (t26 (if f == 1 then o else t26 o 34) 32)) 23)) 33)
            else (0, bnew)
          else if t4 t j e == 1 then
            if bget t (e + 1) == 5 then
              ((g + 1) * 4 + 3, t26 (t65 (t26 (t6 16777216 t (e + 1) g (t26 (if f == 1 then o else t26 o 34) 32)) 23)) 33)
            else if t4 t (e + 1) g == 1 then ((g + 1) * 4 + 2, if f == 1 then o else t26 o 34)
            else (0, bnew)
          else (0, bnew)
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)
  else (0, bnew)

-- the characters of a name from i on have a dot
def t328 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if bget t i == 1 then (if bget t (i + 1) == 46 then 1 else t328 n t (i + 2)) else 0
-- at j a constructor `.red`, `C.red`
def t329 (t : Buf) (j : UInt64) : UInt64 := if bget t j == 14 then t328 16777216 t (j + 1) else 0

-- the names `a b … =>` from j on, none with a dot: the position after the `=>` (0: reject), and one word 8 for each
def t369 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, j, k, o => (0, o)
  | n + 1, t, j, k, o =>
    let e := t0 t j;
    if bget t j == 19 then (j + 1, o)
    else if (if bget t j == 14 then if e == 0 then 0 else if t329 t j == 1 then 0 else if k < 10 then 1 else 0 else 0) == 1 then t369 n t e (k + 1) (t26 o 8)
    else (0, o)
-- the characters after the last dot of the name at i
def t370 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if t328 16777216 t i == 1 then t370 n t (i + 2) else i
-- `let a := $.c@k ;` for the names from j on; c: its characters from x to y
def t371 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, j, k, x, y, o => o
  | n + 1, t, j, k, x, y, o =>
    let e := t0 t j;
    if bget t j == 14 then
      t371 n t e (k + 1) x y (if t4 t j e == 1 then o else
        t26 (t26 (t26 (t26 (t26 (t26 (t6 16777216 t x y (t26 (t26 (t26 (t26 (t26 (t26 (t6 16777216 t j e (t26 o 2)) 9) 14) 1) 36) 1) 46)) 1) 64) 1) (48 + k)) 0) 13)
    else o

-- the constructors `C.red | .green … =>` from j on
def t348 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, j, o => (0, bnew)
  | n + 1, t, j, o =>
    let e := t0 t j;
    if (if e == 0 then 0 else t329 t j) == 1 then
      if bget t e == 19 then ((e + 1) * 4, t26 (t6 16777216 t j e o) 33)
      else if bget t e == 18 then t348 n t (e + 1) (t26 (t6 16777216 t j e o) 18)
      else (0, bnew)
    else (0, bnew)

def t7 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t0 t j;
  if j < bsize t then
    if e == 0 then (0, bnew)
    else if bget t j == 5 then if bget t e == 19 then
        ((e + 1) * 4 + 1, t26 (t5 (t26 (t6 16777216 t j e (t26 (if f == 1 then o else t26 o 34) 32)) 23)) 33)
      else t60 16777216 t j (t26 (t26 (if f == 1 then o else t26 o 34) 32) 6)
    else if t4 t j e == 1 then if bget t e == 19 then ((e + 1) * 4 + 2, if f == 1 then o else t26 o 34) else (0, bnew)
    else if bget t j == 14 then if bget t e == 19 then
        if t2 t j e == 1 then (0, bnew) else if t3 t j e == 1 then (0, bnew) else if t329 t j == 1 then (0, bnew) else
        ((e + 1) * 4 + 2, t26 (t5 (t26 (t6 16777216 t j e (t26 (if f == 1 then o else t26 o 34) 2)) 9)) 13)
      else (0, bnew)
    else if bget t j == 6 then if f == 1 then t8 t j o else (0, bnew)
    else (0, bnew)
  else (0, bnew)

-- an arm of a match on an enum (cell 0 in the result), or the first arm (f = 1) of any match
def t327 (t : Buf) (j f : UInt64) (o : Buf) : UInt64 × Buf :=
  if t329 t j == 1 then
    let o1 := t26 o (if f == 1 then 109 else 110);
    let e := t0 t j;
    if (if e == 0 then 0 else bget t e) == 14 then
      let (q, o2) := t369 16777216 t e 1 (t6 16777216 t j e o1);
      if q == 0 then (0, bnew) else (q * 4, t371 16777216 t e 1 (t370 16777216 t (j + 1)) (e - 1) (t26 o2 33))
    else t348 16777216 t j o1
  else if f == 1 then t7 t j 1 o
  else
    let (q, o1) := t7 t j 0 (t26 o 110);
    if (q &&& 3) == 2 then (q, o1) else (0, bnew)
-- the cell of the result q
def t349 (q : UInt64) : UInt64 := if (q &&& 3) == 0 then 6 else q &&& 3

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
              let (q, o1) := t327 t (e + 1) 1 (t26 o 13);
              if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (t349 q)) 0 o1
            else if bget s d == 5 then
              let (q, o1) := t64 t (e + 1) 1 (t26 o 13);
              if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
            else bnew
          else bnew
        else if t2 t i e == 1 then bnew
        else if k == 18 then bnew
        else if k == 19 then bnew
        else if k == 15 then
          if bget s d == 4 then t9 n t e d (bset s d 5) 1 (t26 (t65 (t26 (t26 o 13) 2)) 9)
          else if bget s d == 5 then bnew
          else t9 n t e d s 1 (t26 o 15)
        else if k == 6 then t9 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else t26 s 0) 1 (t26 o 6)
        else if k == 7 then
          if bget s d == 0 then if d == 0 then bnew else t9 n t e (d - 1) (bset s d 0) 1 (t26 o 7) else bnew
        else t9 n t e d s 1 (t6 16777216 t i e o)
      else if t2 t i e == 1 then
        if bget s d == 1 then bnew else if bget s d == 3 then bnew else t9 n t e d (bset s d 4) 1 (t26 (t5 (t26 o 2)) 9)
      else if t3 t i e == 1 then bnew
      else if k == 18 then
        if bget s d == 1 then
          let (q, o1) := t7 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
        else if bget s d == 3 then
          let (q, o1) := t64 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (q &&& 3)) 0 o1
        else if bget s d == 2 then bnew
        else if bget s d == 6 then
          let (q, o1) := t327 t e 0 o;
          if q == 0 then bnew else t9 n t (q >>> 2) d (bset s d (t349 q)) 0 o1
        else t9 n t e d s 0 (t26 o 18)
      else if k == 6 then t9 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else t26 s 0) 0 (t26 o 6)
      else if k == 7 then
        if bget s d == 1 then bnew else if bget s d == 3 then bnew else if d == 0 then bnew else t9 n t e (d - 1) (bset s d 0) 0 (t26 o 7)
      else if k == 1 then
        if d == 0 then if bget s 0 == 1 then bnew else if bget s 0 == 3 then bnew else t9 n t e 0 (bset s 0 0) 0 (t26 o 1) else bnew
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
  t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 u id) (bget t (j + 1))) (bget t (j + 2))) (bget t (j + 3))) (bget t (j + 4))) (bget t (j + 5))) (bget t (j + 6))) (bget t (j + 7))) (bget t (j + 8))

def t61 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 × Buf
  | 0, t, j, u, id => (0, bnew)
  | n + 1, t, j, u, id =>
    if j + 9 < bsize t then
      if bget t j == 5 then
        if t13 16777216 u 0 id t j == 1 then (0, bnew)
        else if bget t (j + 9) == 19 then (j + 10, t15 u id t j)
        else if bget t (j + 9) == 18 then t61 n t (j + 10) (t15 u id t j) id
        else (0, bnew)
      else (0, bnew)
    else (0, bnew)

def t63 (t : Buf) (j k : UInt64) : UInt64 :=
  k + 2 + 16777216 * (bget t (j + 1) + 256 * bget t (j + 2) + 65536 * bget t (j + 3) + 16777216 * bget t (j + 4) + 1)

def t67 (t : Buf) (j : UInt64) : UInt64 :=
  if j < bsize t then if t0 t j == 0 then 0 else if bget t (t0 t j) == 15 then 1 else 0 else 0

def t62 (t : Buf) (j : UInt64) (u : Buf) (k : UInt64) : UInt64 × Buf :=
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
              else if t13 16777216 u 0 (t63 t j k) t (e + 1) == 1 then (0, bnew)
              else ((g + 1) * 4 + 1, t15 u (t63 t j k) t (e + 1))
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

def t12 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64 → Buf → UInt64
  | 0, t, i, d, s, u, m, c, r => 0
  | n + 1, t, i, d, s, u, m, c, r =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then 0
      else if c == 1 then
        if t3 t i e == 1 then
          if bget t e == 18 then
            if t67 t (e + 1) == 1 then
              let (q, u1) := t62 t (e + 1) u (m + 1);
              if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d (if (q &&& 3) == 2 then 0 else m + 1)) u1 (m + 3) 0 r
            else if bget t (e + 1) == 5 then
              if e + 10 < bsize t then if bget t (e + 10) == 19 then
                t12 n t (e + 11) d (bset s d (m + 1)) (t15 u (m + 1) t (e + 1)) (m + 1) 0 r
              else
                let (q, u1) := t61 16777216 t (e + 1) u (m + 1);
                if q == 0 then 0 else t12 n t q d (bset s d (m + 1)) u1 (m + 1) 0 r
              else 0
            else
              let (q, o1) := t327 t (e + 1) 1 r;
              if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d 0) u (m + 1) 0 o1
          else 0
        else t12 n t e d s u m 1 r
      else if t2 t i e == 1 then t12 n t e d s u m 1 r
      else if bget t i == 18 then
        if bget s d == 0 then t12 n t e d s u m 0 r
        else if t67 t e == 1 then
          let (q, u1) := t62 t e u (bget s d);
          if q == 0 then 0 else t12 n t (q >>> 2) d (if (q &&& 3) == 2 then bset s d 0 else s) u1 m 0 r
        else if bget t e == 5 then
          if e + 9 < bsize t then if bget t (e + 9) == 19 then
            if t13 16777216 u 0 (bget s d) t e == 1 then 0
            else t12 n t (e + 10) d s (t15 u (bget s d) t e) m 0 r
          else
            let (q, u1) := t61 16777216 t e u (bget s d);
            if q == 0 then 0 else t12 n t q d s u1 m 0 r
          else 0
        else
          let (q, o1) := t7 t e 0 r;
          if q == 0 then 0 else t12 n t (q >>> 2) d (bset s d 0) u m 0 o1
      else if bget t i == 6 then t12 n t e (d + 1) (if d + 1 < bsize s then bset s (d + 1) 0 else t26 s 0) u m 0 r
      else if bget t i == 7 then if d == 0 then 0 else t12 n t e (d - 1) s u m 0 r
      else if bget t i == 1 then t12 n t e 0 (bset s 0 0) u m 0 r
      else t12 n t e d s u m 0 r
    else 1

def t11 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if t2 t i (t0 t i) == 1 then 0
      else if t3 t i (t0 t i) == 1 then 0 else t11 n t (t0 t i) else 1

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
    if t12 16777216 t 0 0 (t26 bnew 0) bnew 0 0 bnew == 0 then bnew else
    let o := t9 16777216 t 0 0 (t26 bnew 0) 0 bnew;
    if bsize o < 16777216 then (if t11 16777216 o 0 == 1 then o else bnew) else bnew
  else bnew

def t19 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if 47 < bget t i then if bget t i < 52 then 2 else t19 n t (t0 t i) else t19 n t (t0 t i) else 1

def t17 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, a, e, b => 0
  | n + 1, t, a, e, b => if a < e then if b < bsize t then if bget t a == bget t b then t17 n t (a + 1) e (b + 1) else 0 else 0 else 1

def t18 (s : Buf) (d v : UInt64) : Buf := if d < bsize s then bset s d v else t26 s v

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
  t26 (t32 33554432 (t32 33554432 (t32 33554432 (t26 o 6) b m) m z) b z) 7

-- the state after an atom (PipeSpec.atomSt)
def t35 (q : UInt64) : UInt64 := if q == 0 then 1 else if q == 3 then 4 else q

-- 1: the term of this level may end here (PipeSpec.fin is some)
def t37 (c q : UInt64) : UInt64 :=
  if q == 4 then 1 else if q == 3 then 0 else if c == 0 then 1 else if q == 1 then 1 else if q == 2 then 1 else 0

def t38 : Nat → UInt64 → Buf → Buf
  | 0, c, o => o
  | n + 1, c, o => if 0 < c then t38 n (c - 1) (t26 o 7) else o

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
        t34 n t e (t26 o 6) (t26 (t26 (t26 (t26 (t26 s b) m) c) q) p) y z z 0 0
      else if k == 3 then
        if p == 0 then bnew
        else if t37 c q == 1 then
          t34 n t e (t26 (t36 o b m c q) 7) s (bget s (p + 4)) (bget s p) (bget s (p + 1)) (bget s (p + 2)) (t35 (bget s (p + 3)))
        else bnew
      else if k == 4 then
        if q == 1 then t34 n t e (t26 o 6) s p b m (c + 1) 0 else bnew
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
    let o := t34 16777216 t 0 bnew (t26 bnew 0) 0 0 0 0 0;
    if bsize o < 16777216 then o else bnew
  else bnew

/-! The CONDITION stage (`t41`; specification `DsSpec.cmpDs`): `>=` `<=` `!=` `&&` `||` `!` and `( c )` in an `if`
condition become `<` / `>` / `==` tests and 0/1 values (DsSpec.lean explains the rewrite).  `t71` is the rewrite, one token per
step: the stack `s` (top at `d`) holds DsSpec.cgo's cells, `o` the output; `t23` classifies the condition or parenthesis
ahead (`DsSpec.scan`), `t28` pops finished elements (mode 0) / or-chain elements (mode 1), `t72` ends a condition.
`t27`: nothing to rewrite, the tokens pass unchanged (no allocation).  Small helpers share a def through a selector
(`t25 j`: token classes, `t70 j`: emitted words and the stack push), because the x86-64 self-host source (C + JX86) is
at nano's 512-def limit. -/

def t24 (n w l o q : UInt64) : UInt64 :=
  if q == 1 then 0 else if o == 1 then 4 else if l == 1 then 3 else if 1 < n then 3
  else if n == 1 then if w == 1 then 3 else 1 else 0

def t25 (j k : UInt64) : UInt64 :=
  if j == 0 then (if k == 20 then 1 else if k == 23 then 1 else if 59 < k then if k < 64 then 1 else 0 else 0)
  else if j == 1 then
    (if k == 5 then 1 else if k == 14 then 1 else if k == 22 then 1
     else if 9 < k then if k < 13 then 1 else if 23 < k then if k < 32 then 1 else if 38 < k then if k < 48 then 1 else 0 else 0 else 0
     else 0)
  else if j == 2 then (if 60 < k then if k < 64 then 1 else 0 else 0)
  else if j == 4 then (if k == 23 then 23 else if k == 63 then 23 else if k == 60 then 60 else if k == 62 then 60 else 20)
  else if j == 5 then (if k == 64 then 1 else if k == 65 then 1 else if k == 7 then 1 else if k == 33 then 1 else 0)
  else (if k == 7 then 1 else if k == 33 then 1 else 0)

def t23 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, d, n, w, l, o, q => 0
  | m + 1, t, i, d, n, w, l, o, q =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then t24 n w l o q
      else if k == 6 then t23 m t e (d + 1) n w l o q
      else if k == 7 then if d == 0 then t24 n w l o q else t23 m t e (d - 1) n w l o q
      else if d == 0 then
        if k == 33 then t24 n w l o q
        else if t25 0 k == 1 then t23 m t e d (n + 1) (if t25 2 k == 1 then 1 else w) l o q
        else if k == 64 then t23 m t e d n w 1 o q
        else if k == 66 then t23 m t e d n w 1 o q
        else if k == 65 then t23 m t e d n w 1 1 q
        else if k == 32 then t23 m t e d n w l o 1
        else t23 m t e d n w l o q
      else t23 m t e d n w l o q
    else t24 n w l o q

def t27 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0
      else if bget t i == 32 then if t23 16777216 t (t0 t i) 0 0 0 0 0 0 == 1 then t27 n t (t0 t i) else 0
      else if 60 < bget t i then if bget t i < 67 then 0 else t27 n t (t0 t i)
      else t27 n t (t0 t i)
    else 1

def t70 (j : UInt64) (o : Buf) (a b : UInt64) : Buf :=
  if j == 0 then t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 5) a) b) b) b) b) b) b) b
  else if j == 2 then
    t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 23) 5) 1) 0) 0) 0) 0) 0) 0) 0) 33
  else if a + 1 < bsize o then bset o (a + 1) b else t26 o b

def t28 : Nat → UInt64 → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, j, s, d, o => (d, o)
  | n + 1, j, s, d, o =>
    if j == 0 then
      if bget s d == 10 then t28 n 0 s (d - 1) (t26 (t70 0 (t26 o 34) 0 0) 7)
      else if bget s d == 11 then t28 n 0 s (d - 1) (t26 o 7)
      else (d, o)
    else if bget s d == 12 then t28 n j s (d - 1) (t26 o 7) else (d, o)

def t72 (s : Buf) (d k : UInt64) (o : Buf) : UInt64 × Buf :=
  if bget s d == 13 then if k == 33 then (d, t70 2 o 0 0) else (0, o)
  else if bget s d == 15 then
    if k == 7 then
      if bget s (d - 1) == 10 then (d, t70 2 o 0 0)
      else if bget s (d - 1) == 11 then (d, t26 (t70 0 (t70 2 o 0 0) 0 0) 34)
      else (0, o)
    else (0, o)
  else (0, o)

def t42 (s : Buf) (d k : UInt64) (o : Buf) : UInt64 × Buf :=
  let (d1, o1) := t28 67108864 0 s d (t70 0 o 1 0);
  if bget s d1 == 12 then
    let (d2, o2) := t28 67108864 1 s d1 (t70 0 (t26 (t70 0 (t70 2 o1 0 0) 1 0) 34) 0 0);
    t72 s d2 k o2
  else t72 s d1 k o1

def t44 (c : UInt64) (o : Buf) : Buf :=
  if 7 < c then t26 (t70 0 (t26 (t26 o 7) 33) 0 0) 34 else t26 (t26 o 7) 33

def t71 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, t, i, d, s, o => bnew
  | n + 1, t, i, d, s, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      let c := bget s d;
      if e == 0 then bnew
      else if c == 0 then
        if k == 6 then t71 n t e (d + 1) (t70 3 s d 0) (t26 o 6)
        else if k == 7 then if d == 0 then bnew else t71 n t e (d - 1) s (t26 o 7)
        else if k == 32 then
          let q := t23 16777216 t e 0 0 0 0 0 0;
          if q == 1 then t71 n t e d s (t26 o 32)
          else if q == 4 then t71 n t e (d + 3) (t70 3 (t70 3 (t70 3 s d 13) (d + 1) 12) (d + 2) 1) (t26 (t26 (t26 o 32) 6) 32)
          else if (if q == 0 then bget t e else 6) == 6 then t71 n t e (d + 2) (t70 3 (t70 3 s d 13) (d + 1) 1) (t26 o 32)
          else t71 n t e (d + 1) (t70 3 s d 16) (t26 o 32)
        else if 60 < k then if k < 67 then bnew else t71 n t e d s (t6 16777216 t i e o)
        else t71 n t e d s (t6 16777216 t i e o)
      else if c < 3 then
        if k == 66 then t71 n t e d (bset s d (3 - c)) o
        else if k == 6 then
          let q := t23 16777216 t e 0 0 0 0 0 0;
          if q == 0 then t71 n t e (d + 1) (t70 3 (bset s d (c + 3)) d 0) (t26 (t26 (t26 (t26 o 6) 32) 6) 6)
          else if q == 4 then
            t71 n t e (d + 3) (t70 3 (t70 3 (t70 3 (bset s d (c + 9)) d 15) (d + 1) 12) (d + 2) 1) (t26 (t26 (t26 (t26 o 6) 32) 6) 32)
          else t71 n t e (d + 2) (t70 3 (t70 3 (bset s d (c + 9)) d 15) (d + 1) 1) (t26 (t26 o 6) 32)
        else if t25 1 k == 1 then t71 n t e d (bset s d (c + 3)) (t6 16777216 t i e (t26 (t26 (t26 o 6) 32) 6))
        else bnew
      else if c < 4 then bnew
      else if c < 6 then
        if k == 6 then t71 n t e (d + 1) (t70 3 s d 0) (t26 o 6)
        else if t25 1 k == 1 then t71 n t e d s (t6 16777216 t i e o)
        else if t25 0 k == 1 then
          t71 n t e d (bset s d (6 + 2 * ((c - 4 + t25 2 k) &&& 1))) (t26 (t26 (t26 o 7) (t25 4 k)) 6)
        else if t25 5 k == 1 then
          let o1 := t26 (t26 (t26 o 7) 114) 33;
          t71 n t i d (bset s d (c + 6)) (if c == 5 then t26 (t70 0 o1 0 0) 34 else o1)
        else bnew
      else if c < 10 then
        if k == 6 then t71 n t e (d + 1) (t70 3 s d 0) (t26 o 6)
        else if t25 1 k == 1 then t71 n t e d s (t6 16777216 t i e o)
        else if t25 5 k == 1 then
          t71 n t i d (bset s d (((c - 6) >>> 1) + 10)) (t44 c o)
        else bnew
      else if c < 12 then
        if k == 64 then t71 n t e (d + 1) (t70 3 s d 1) o
        else if k == 65 then
          let (d1, o1) := t28 67108864 0 s d (t70 0 o 1 0);
          if bget s d1 == 12 then t71 n t e (d1 + 2) (t70 3 (t70 3 s d1 12) (d1 + 1) 1) (t26 (t26 (t26 (t70 0 (t70 2 o1 0 0) 1 0) 34) 6) 32)
          else bnew
        else if t25 6 k == 1 then
          let (q, o1) := t42 s d k o;
          if q == 0 then bnew else t71 n t e (q - 1) s o1
        else bnew
      else if c == 16 then
        if k == 6 then t71 n t e (d + 1) (t70 3 s d 0) (t26 o 6)
        else if t25 1 k == 1 then t71 n t e d s (t6 16777216 t i e o)
        else if k == 33 then t71 n t e (d - 1) s (t26 (t26 o 114) 33)
        else bnew
      else bnew
    else if d == 0 then if bget s 0 == 0 then o else bnew else bnew

def t41 (t : Buf) : Buf :=
  if t27 16777216 t 0 == 1 then t
  else
    let o := t71 33554432 t 0 0 (t26 bnew 0) bnew;
    if bsize o < 16777216 then o else bnew

/-! The OPERATOR FORMS (`t97`; specification `OpSpec.ops`, Nano/Lexer/OpSpec.lean): `~~~ E` (token 54) becomes
`( E ^^^ M )` and a prefix `- E` becomes `( E * M )`, M = 2^64 - 1; `UInt64.add A B` (token 55 = `.`) becomes `( A + B )`,
`max P Q`, `min P Q` (one token each) become an `if` (`t101`, `t102`).  `t95` is the rewrite, one token per step: the stack `s` (top at `d`) holds
OpSpec.go's cells, `q` its state (6: an argument just ended, a step without a token), `o` the output; `t93` tells what a token
is (`OpSpec.kind`), `t94` ends the finished prefix operators (`OpSpec.pop`), `t103` writes the end of one; `t99` is the
operator of a name token (`OpSpec.mtag`; one row per operator: its name read by `t98` as a number, 6 bits per letter).
`t96`: 1 there is no such form (the tokens pass unchanged, no allocation), 2 there is one, 0 a malformed token before one
(`p`: the token before). -/

def t103 (o : Buf) (k : UInt64) : Buf :=
  t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o k) 5) 255) 255) 255) 255) 255) 255) 255) 255) 7

def t93 (a q : UInt64) : UInt64 :=
  if a == 54 then if q == 1 then 4 else if q == 5 then 4 else 2
  else if a == 11 then if q == 0 then 1 else if q == 4 then 1 else 0
  else if a == 28 then 3 else if a == 29 then 3 else if a == 55 then 4 else 0

def t94 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, s, d, h, o => (d, o)
  | n + 1, s, d, h, o =>
    if bget s d == 0 then (d, o)
    else if bget s d == 1 then if h == 3 then (d, o) else t94 n s (d - 1) h (t103 o 12)
    else if bget s d == 2 then t94 n s (d - 1) h (t103 o 22)
    else (d, o)

def t98 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, e, h => 0
  | n + 1, t, i, e, h =>
    if i + 1 < e then
      if bget t (i + 1) < 65 then 0 else if 127 < bget t (i + 1) then 0
      else t98 n t (i + 2) e (h * 64 + (bget t (i + 1) - 64))
    else h

-- the letters of the name token at i..e as a number
def t100 (t : Buf) (i e : UInt64) : UInt64 :=
  if bget t i == 14 then if e < i + 23 then t98 16777216 t (i + 1) e 0 else 0 else 0

def t99 (t : Buf) (i e : UInt64) : UInt64 :=
  let h := t100 t i e;
  if h == 137508 then 10
  else if h == 212322 then 11
  else if h == 187756 then 12
  else if h == 232434 then 22
  else if h == 150134 then 24
  else if h == 187364 then 25
  else if h == 11672484 then 26
  else if h == 183282 then 27
  else if h == 14534004849138100 then 28
  else if h == 930176310446553652 then 29
  else 0

-- the name token at i..e: 2 when it is not `max` or `min`, else the end of its two one-token operands (1: there are
-- none, 0: a bad token)
def t101 (t : Buf) (i e : UInt64) : UInt64 :=
  let m := t100 t i e;
  let w := if m == 186488 then 186990 else m;
  if w == 186990 then if e < bsize t then
    let g := t0 t e;
    if g == 0 then 0
    else if t31 t e g == 0 then if g < bsize t then
      let h := t0 t g;
      if h == 0 then 0
      else if t31 t g h == 0 then if bget t h == 55 then 1 else h
      else 1
      else 1
    else 1
  else 1
  else 2

-- `( if A < B then D else C )`: c is where C ends and D starts, h where D ends; `max` (m = 186488): A = C, else A = D
def t102 (t : Buf) (i c h m : UInt64) (o : Buf) : Buf :=
  let a := t26 (t26 o 6) 32;
  let p := if m == 186488 then t6 16777216 t c h (t26 (t6 16777216 t i c a) 20) else t6 16777216 t i c (t26 (t6 16777216 t c h a) 20);
  t26 (t6 16777216 t i c (t26 (t6 16777216 t c h (t26 p 33)) 34)) 7

-- the state after an operand: 6 when a named operator waits for it
def t104 (s : Buf) (d : UInt64) : UInt64 := if bget s d < 3 then 1 else 6

def t95 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, d, s, q, o => bnew
  | n + 1, t, i, d, s, q, o =>
    if q == 6 then
      let c := bget s d;
      if c == 3 then t95 n t i (d - 1) s 1 (t26 o 7)
      else t95 n t i d (bset s d 3) 5 (t26 o (c - 3))
    else if i < bsize t then
      let e := t0 t i;
      if e == 0 then bnew
      else if bget t e == 55 then
        if (q &&& 3) == 1 then bnew
        else if e + 1 < bsize t then
          let g := t0 t (e + 1);
          let m := t99 t (e + 1) g;
          if g == 0 then bnew else if m == 0 then bnew
          else if bget t i == 3 then t95 n t g (d + 1) (t70 3 s d (m + 3)) 5 (t26 o 6)
          else bnew
        else bnew
      else
        let k := t31 t i e;
        let u := t93 (bget t i) q;
        if k == 0 then
          let h := t101 t i e;
          if h == 2 then t95 n t e d s (t104 s d) (t6 16777216 t i e o)
          else if h < 2 then bnew
          else if (q &&& 3) == 1 then bnew
          else t95 n t h d s (t104 s d) (t102 t e (t0 t e) h (t100 t i e) o)
        else if k == 2 then t95 n t e (d + 1) (t70 3 s d 0) 0 (t6 16777216 t i e o)
        else if u == 4 then bnew
        else if u - 1 < 2 then t95 n t e (d + 1) (t70 3 s d u) (5 - u) (t26 o 6)
        else if 1 < q then bnew
        else
          let (d1, o1) := t94 16777216 s d u o;
          if k == 3 then if d1 == 0 then bnew
            else t95 n t e (d1 - 1) s (t104 s (d1 - 1)) (t6 16777216 t i e o1)
          else t95 n t e d1 s (if u == 3 then 2 else 0) (t6 16777216 t i e o1)
    else if 1 < q then bnew
    else
      let (d1, o1) := t94 16777216 s d 0 o;
      if d1 == 0 then o1 else bnew

def t96 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, p => 0
  | n + 1, t, i, p =>
    if i < bsize t then
      if t0 t i == 0 then 0
      else if bget t i == 54 then 2
      else if bget t i == 55 then 2
      else if bget t i == 11 then
        if t31 t p i == 0 then t96 n t (t0 t i) i else if t31 t p i == 3 then t96 n t (t0 t i) i else 2
      else
        let h := t101 t i (t0 t i);
        if h == 0 then 0 else if 2 < h then 2 else t96 n t (t0 t i) i
    else 1

def t97 (t : Buf) : Buf :=
  let r := t96 16777216 t 0 0;
  if r == 1 then t
  else if r == 2 then
    let o := t95 33554432 t 0 0 (t26 bnew 0) 0 bnew;
    if bsize o < 16777216 then o else bnew
  else bnew

/-! The DEFINITION-FORM stage (`t127`; specification `FunSpec.fnDs`, Nano/Lexer/FunSpec.lean): a def whose type has arrows
and whose body is a `fun`, or which is written with equations, gets named parameters.  `t126` is the rewrite, one token per
step: `m` the mode (`FunSpec.fn`), `p` where the type of the next parameter starts, `e` where the words after the typed
group being read start (0: no name read yet).  `t123`: 0 a malformed token or a pattern
Lean rejects (`t125` its names, `t122` a name twice), 1 nothing to rewrite (the tokens pass unchanged, no allocation), 2
else.  `t112`-`t116`: words of a type, its end, the arrow of its first parameter (0: none), a type of a def to rewrite, the
type of a typed group; `t117`: a clause of names; `t131`: no `match` or `let`
in a value of the equations; `t118` emits `( a : T )`, `t119` `: R :=`, `t121` the header of equations
on one or two parameters (`t129`: an identifier from its packed bytes). -/

def t112 (k : UInt64) : UInt64 := if k < 64 then ((k - k + 515396272344) >>> k) &&& 1 else 0

def t113 : Nat → Buf → UInt64 → UInt64
  | 0, t, p => p
  | n + 1, t, p => if p < bsize t then if t112 (bget t p) == 1 then t113 n t (p + 1) else p else p

def t114 : Nat → Buf → UInt64 → UInt64
  | 0, t, p => 0
  | n + 1, t, p =>
    if p < bsize t then if bget t p == 17 then p else if t112 (bget t p) == 1 then t114 n t (p + 1) else 0 else 0

/-- 1 iff one of the types at `p` before an `→` is a bare `Nat` (`FunSpec.hasNat`); `s` = 1: a type starts at `p` -/
def t157 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, p, s => 0
  | n + 1, t, p, s =>
    if p < bsize t then
      if t112 (bget t p) == 1 then
        if (if s == 1 then (if bget t p == 35 then (if bget t (p + 1) == 17 then 1 else 0) else 0) else 0) == 1 then 1
        else t157 n t (p + 1) (if bget t p == 17 then 1 else 0)
      else 0
    else 0

def t115 (t : Buf) (i : UInt64) : UInt64 :=
  let j := t113 16777216 t i;
  if bget t j == 9 then (if bget t (j + 1) - 72 < 2 then 1 else 0)
  else if bget t j == 18 then (if t157 16777216 t i 1 == 1 then 0 else 1) else 0

def t116 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if bget t i == 14 then (if t0 t i == 0 then 0 else t116 n t (t0 t i)) else if bget t i == 8 then i + 1 else 0
    else 0

def t117 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if bget t i == 14 then
      if t0 t i == 0 then 0
      else if bget t (t0 t i) == 19 then 1 else if bget t (t0 t i) == 15 then t117 n t (t0 t i + 1) else 0
    else 0

def t131 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, c => 0
  | n + 1, t, i, c =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then 0
      else if k == 1 then 1
      else if c == 0 then t131 n t e (if k == 9 then 1 else if k == 6 then 1 else 0)
      else if k == 2 then 0
      else if t2 t i e == 1 then 0
      else t131 n t e (if k == 9 then c + 1 else if k == 6 then c + 1 else if k == 13 then c - 1 else if k == 7 then c - 1 else c)
    else 1

def t118 (t : Buf) (i j p q : UInt64) (o : Buf) : Buf :=
  t26 (t6 16777216 t p q (t26 (t6 16777216 t i j (t26 o 6)) 8)) 7

def t119 (t : Buf) (p : UInt64) (o : Buf) : Buf := t26 (t6 16777216 t p (t113 16777216 t p) (t26 o 8)) 9

def t120 : Nat → UInt64 → Buf → Buf
  | 0, v, o => o
  | n + 1, v, o => if v == 0 then t26 o 0 else t120 n (v >>> 8) (t26 (t26 o 1) (v &&& 255))

def t129 (v : UInt64) (o : Buf) : Buf := t120 9 v (t26 o 14)

def t121 (t : Buf) (p : UInt64) (o : Buf) : UInt64 × Buf :=
  let q := t114 16777216 t p;
  let a := t114 16777216 t (q + 1);
  let r := if a == 0 then q + 1 else a + 1;
  if q == 0 then (0, bnew)
  else if t114 16777216 t r == 0 then
    let o1 := t26 (t6 16777216 t p q (t26 (t129 8995 (t26 o 6)) 8)) 7;
    let o2 := if a == 0 then o1 else t26 (t6 16777216 t (q + 1) a (t26 (t129 2302755 (t26 o1 6)) 8)) 7;
    let o3 := t129 8995 (t129 448345170285 (t119 t r o2));
    (1, t26 (t129 1752459639 (if a == 0 then o3 else t129 2302755 (t26 o3 15))) 18)
  else (0, bnew)

def t122 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, e, j => 1
  | n + 1, t, i, e, j =>
    if j < bsize t then
      if t0 t j == 0 then 1
      else if bget t j == 19 then 0 else if bget t j == 9 then 0
      else if t17 16777216 t i e j == 1 then 1 else t122 n t i e (t0 t j)
    else 0

def t124 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => a
  | n + 1, t, i, a => if bget t i == 1 then t124 n t (i + 2) (a * 256 + bget t (i + 1)) else a

def t125 (t : Buf) (i : UInt64) : UInt64 :=
  let v := t124 9 t (i + 1) 0;
  if v == 1852796517 then 1 else if v == 1936682341 then 1 else if v == 1953658213 then 1 else if v == 439721161573 then 1
  else if v == 115944058942821 then 1 else if v == 29681618674021221 then 1 else 0

def t123 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, z, q => 0
  | n + 1, t, i, z, q =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then 0
      else if (if k == 14 then (if z == 2 then (if t4 t i e == 1 then 0 else if t125 t i == 1 then 1 else t122 16777216 t i e e) else 0) else 0) == 1 then 0
      else t123 n t e
        (if k == 18 then 2 else if k == 2 then 1 else if k == 19 then 0 else if k == 9 then 0
          else if z == 2 then 2 else if k == 6 then (if z == 1 then 2 else 0) else 0)
        (if k - 71 < 3 then 2 else if k == 8 then (if t115 t e == 1 then 2 else q) else q)
    else q

-- the words after a typed group whose type starts at u, if that type is [p, q) (0: it is not, or u is 0)
def t130 (t : Buf) (p q u : UInt64) : UInt64 :=
  if u == 0 then 0 else if t17 16777216 t p q u == 1 then (if bget t (u + (q - p)) == 7 then u + (q - p) + 1 else 0) else 0

def t126 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, m, p, e, o => bnew
  | n + 1, t, i, m, p, e, o =>
    if i < bsize t then
      let j := t0 t i;
      let k := bget t i;
      if j == 0 then bnew
      else if m == 0 then
        if k - 71 < 3 then bnew
        else if (if k == 8 then t115 t j else 0) == 1 then
          let s := t113 16777216 t j;
          t126 n t (if bget t s == 9 then s + 2 else s) 1 j 0 o
        else t126 n t j 0 0 0 (t6 16777216 t i j o)
      else if k == 14 then
        let q := t114 16777216 t p;
        let v := bget t j;
        let c := if m == 3 then t130 t p q (t116 16777216 t j) else if m == 4 then (if v == 15 then j + 1 else if v == 19 then j else 0) else j;
        if q == 0 then bnew
        else if c == 0 then bnew
        else t126 n t (if m == 3 then j else c) (if m == 3 then 3 else if m == 4 then (if v == 15 then 4 else 2) else 2) (q + 1)
          (if m == 3 then c else 0) (t118 t i j p q o)
      else if m == 3 then
        if k == 8 then if e == 0 then bnew else t126 n t e 2 p 0 o else bnew
      else if m == 4 then bnew
      else if k == 6 then t126 n t j 3 p 0 o
      else if m == 2 then
        if (if k == 71 then 19 else k) == 19 then
          if bget t j - 72 < 2 then t126 n t (j + 1) 1 p 0 o
          else if t114 16777216 t p == 0 then t126 n t j 0 0 0 (t119 t p o) else bnew
        else bnew
      else if k == 18 then
        if t131 16777216 t j 0 == 0 then bnew
        else if t117 16777216 t j == 1 then t126 n t j 4 p 0 o
        else
          let (c, o1) := t121 t p o;
          if c == 0 then bnew else t126 n t j 0 0 0 o1
      else bnew
    else if m == 0 then o else bnew

def t127 (t : Buf) : Buf :=
  let k := t123 16777216 t 0 0 1;
  if k == 0 then bnew else if k == 1 then t
  else
    let o := t126 16777216 t 0 0 0 0 bnew;
    if bsize o < 16777216 then o else bnew

/-! The COUNTER stage (`t152`; specification `DsSpec.ctrDs`, `CtrSpec.go`): a def whose body is a `match` on its own `Nat` parameter becomes a fuel loop. -/

-- `CtrSpec.upto`: the next token c outside parentheses (d open), the next `def` or the end (0: malformed)
def t140 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, c, d => 0
  | n + 1, t, i, c, d =>
    if i < bsize t then
      let j := t0 t i;
      let k := bget t i;
      if j == 0 then 0
      else if k == 1 then i
      else if (if k == c then d else 1) == 0 then i
      else t140 n t j c (if k == 6 then d + 1 else if k == 7 then (if d == 0 then 0 else d - 1) else d)
    else i

-- the end of the token at i (0: none)
def t147 (t : Buf) (i : UInt64) : UInt64 := if i < bsize t then t0 t i else 0

-- `CtrSpec.plus`: a name and `+` at i
def t141 (t : Buf) (i : UInt64) : UInt64 :=
  let j := t147 t i;
  if j == 0 then 0 else if bget t i == 14 then (if bget t j == 10 then 1 else 0) else 0

-- at p: `)`, then `(` or `:`
def t153 (t : Buf) (p : UInt64) : UInt64 :=
  if bget t p == 7 then (if bget t (p + 1) == 6 then 1 else if bget t (p + 1) == 8 then 1 else 0) else 0

-- `CtrSpec.tyT`: the `)` that ends the type at p (0: none)
def t142 : Nat → Buf → UInt64 → UInt64
  | 0, t, p => 0
  | n + 1, t, p =>
    if p < bsize t then
      if t153 t p == 1 then p
      else if t112 (bget t p) == 1 then t142 n t (p + 1) else 0
    else 0

-- `CtrSpec.tyG`: the same for a type that may be a structure's name
def t154 (t : Buf) (p : UInt64) : UInt64 :=
  let q := if bget t p == 121 then p + 1 else p;
  if bget t q == 14 then
    let j := t0 t q;
    if j == 0 then 0 else if bget t j == 7 then j else 0
  else if p == q then t142 16777216 t p
  else if bget t q == 3 then (if bget t (q + 1) == 7 then q + 1 else 0) else 0

-- `CtrSpec.tyR`: the end of the type at p
def t155 (t : Buf) (p : UInt64) : UInt64 :=
  let q := if bget t p == 121 then p + 1 else p;
  if bget t q == 14 then (if t0 t q == 0 then q else t0 t q) else t113 16777216 t q

-- the words [i, j) are the words [x, y)
def t150 (t : Buf) (i j x y : UInt64) : UInt64 := if j - i == y - x then t17 16777216 t i j x else 0

-- `CtrSpec.occ`: the name [x, y) occurs in [i, e) before the next `def` (1; also if malformed)
def t143 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, i, e => 1
  | n + 1, t, x, y, i, e =>
    if i < e then
      let j := t0 t i;
      if j == 0 then 1 else if bget t i == 1 then 0 else if t150 t i j x y == 1 then 1 else t143 n t x y j e
    else 0

-- the clause with pattern at p and body [b, e) may be used: the pattern is `n + …`, or `n` (at [x, y)) does not occur in the body
def t145 (t : Buf) (x y p b e : UInt64) : UInt64 :=
  if (if t17 16777216 t x y p == 1 then bget t (p + (y - x)) else 0) == 10 then 1
  else if t143 16777216 t x y b e == 0 then 1 else 0

-- `CtrSpec.hdr`: q = 0: the types with arrows; else the names with commas, the name [x, y) replaced by the words [p, q)
def t144 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, g, z, p, q, x, y, o => bnew
  | n + 1, t, i, g, z, p, q, x, y, o =>
    if i < bsize t then
      let j := t0 t i;
      let k := bget t i;
      if j == 0 then bnew
      else if g == 0 then
        if k == 6 then (if bget t j == 14 then t144 n t j 1 z p q x y o else bnew)
        else if k == 8 then
          let s := t155 t j;
          if bget t s == 9 then (if q == 0 then t6 16777216 t j s o else o) else bnew
        else bnew
      else if k == 14 then
        if q == 0 then
          let u := t116 16777216 t j;
          if u == 0 then bnew
          else
            let v := t154 t u;
            if v == 0 then bnew else t144 n t j 1 0 p q x y (t26 (t6 16777216 t u v o) 17)
        else
          let o1 := if z == 1 then o else t26 o 15;
          if t150 t i j x y == 1 then t144 n t j 1 0 p q x y (t6 16777216 t p q o1)
          else t144 n t j 1 0 p q x y (t6 16777216 t i j o1)
      else if k == 8 then
        let v := t154 t j;
        if v == 0 then bnew else t144 n t (v + 1) 0 z p q x y o
      else bnew
    else bnew

-- `CtrSpec.isStr`: a structure or an enum is declared from i on with the name [x, y) (1; also if malformed)
def t156 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, i => 1
  | n + 1, t, x, y, i =>
    if i < bsize t then
      let j := t0 t i;
      if j == 0 then 1 else if (if (if bget t i == 107 then 105 else bget t i) == 105 then t150 t j (t147 t j) x y else 0) == 1 then 1 else t156 n t x y j
    else 0

-- `CtrSpec.form`: r: the header, [x, y): the counter, the patterns [p, e) and [u + 1, v), the bodies [e + 1, u) and from v + 1 on.  (0, _): rejected
def t149 (t : Buf) (r x y p e u v : UInt64) (o : Buf) : UInt64 × Buf :=
  if (if bget t x == 14 then t4 t x y else 1) == 1 then (0, o)
  else if t156 16777216 t x y 0 == 1 then (0, o)
  else if t145 t x y p (e + 1) u == 0 then (0, o)
  else if t145 t x y (u + 1) (v + 1) (bsize t) == 0 then (0, o)
  else
    let o := t144 16777216 t r 0 1 0 0 x y (t26 o 8);
    if bsize o == 0 then (0, o) else
    let o := t144 16777216 t r 0 1 p e x y (t26 o 18);
    if bsize o == 0 then (0, o) else
    let o := t144 16777216 t r 0 1 (u + 1) v x y (t26 (t6 16777216 t (e + 1) u (t26 o 19)) 18);
    if bsize o == 0 then (0, o) else (v + 1, t26 o 19)

-- the clauses from p on (after the first `|`): (0, _) rejected, (1, o) not this form, else the def is written and its rest starts there
def t148 (t : Buf) (r x y p : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t140 16777216 t p 19 0;
  if e == 0 then (0, o)
  else if bget t e == 19 then
    let u := t140 16777216 t (e + 1) 18 0;
    if u == 0 then (0, o)
    else if bget t u == 18 then
      let v := t140 16777216 t (u + 1) 19 0;
      if v == 0 then (0, o)
      else if (if bget t v == 19 then (if t141 t p == 1 then 1 else t141 t (u + 1)) else 0) == 1 then t149 t r x y p e u v o
      else (1, o)
    else (1, o)
  else (1, o)

-- the def whose header starts at r (after its name): `CtrSpec.parts`, then `form`
def t146 (t : Buf) (r : UInt64) (o : Buf) : UInt64 × Buf :=
  let e := t140 16777216 t r 9 0;
  if e == 0 then (0, o)
  else if bget t e == 9 then
    let x := t147 t (e + 1);
    if x == 0 then (0, o)
    else if t2 t (e + 1) x == 1 then
      let y := t147 t x;
      let w := t147 t y;
      if y == 0 then (0, o)
      else if w == 0 then (0, o)
      else if (if t3 t y w == 1 then bget t w else 0) == 18 then t148 t r x y (w + 1) o
      else (1, o)
    else (1, o)
  else (1, o)

-- `CtrSpec.go`
def t151 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => bnew
  | n + 1, t, i, o =>
    if bsize o < 16777216 then
      if i < bsize t then
        let j := t0 t i;
        if j == 0 then bnew
        else if bget t i == 1 then
          let r := t147 t j;
          if r == 0 then bnew
          else
            let (b, o1) := t146 t r (t6 16777216 t i r o);
            if b == 0 then bnew else t151 n t (if b == 1 then r else b) o1
        else t151 n t j (t6 16777216 t i j o)
      else o
    else bnew

def t152 (t : Buf) : Buf := if t11 16777216 t 0 == 1 then t else t151 16777216 t 0 bnew

-- the stages between the scope frame and the fuel loops (`DsSpec.dsQ` after `FunSpec.fnDs`): the definition forms `t127`,
-- the counter stage `t152`, the pipeline pass `t30`, the condition stage `t41`, the match desugaring `t20`
-- `Bool` is the enum `%`; `true` (111) and `false` (112) are `%.%t` and `%.%f`; `inductive % where | %f | %t`
def t330 (o : Buf) : Buf := t26 (t26 (t26 (t26 o 14) 1) 37) 0
def t331 (k : UInt64) (o : Buf) : Buf :=
  t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 14) 1) 37) 1) 46) 1) 37) 1) (if k == 111 then 116 else 102)) 0
def t334 (k : UInt64) (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 o 14) 1) 37) 1) k) 0
def t332 (o : Buf) : Buf := t334 116 (t334 102 (t26 (t330 (t26 o 107)) 116))
-- A COMPARISON AS A VALUE (ValSpec).  The old spelling of k; how weakly it binds; it gives a `Bool`
def t335 (k : UInt64) : UInt64 := if k == 83 then 23 else if 76 < k then (if k < 83 then k - 16 else k) else k
def t336 (k : UInt64) : UInt64 := if k == 65 then 4 else if k == 64 then 3 else if k == 66 then 2 else t25 0 k
def t337 (k : UInt64) : UInt64 := if k == 23 then 1 else if 62 < k then (if k < 67 then 1 else 0) else 0
-- the token [i, e) ends every value; a call starts at the word k
def t338 (t : Buf) (i e : UInt64) : UInt64 :=
  let k := bget t i;
  if k == 14 then t3 t i e
  else if k < 20 then (if k == 1 then 1 else if k == 7 then 1 else if k == 13 then 1 else if k == 15 then 1 else if 17 < k then 1 else 0)
  else if k < 35 then (if 32 < k then 1 else 0)
  else if k == 101 then 1 else if k == 103 then 1 else if k == 105 then 1 else if k == 107 then 1 else 0
def t339 (k : UInt64) : UInt64 := if k == 14 then 1 else if 38 < k then (if k < 48 then 1 else 0) else 0
-- `kind`: + 8 if the outermost operator p gives a `Bool`
def t340 (p b z : UInt64) : UInt64 := (if p == 0 then 0 else if z == 1 then (if p == 4 then 3 else 4) else 2) + 8 * b
-- `look`: the value from i on, at depth d; p: the weakest operator so far, b: it gives a `Bool`, z: a call after the last one
def t341 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, d, p, b, z => 1
  | n + 1, t, i, d, p, b, z =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      let v := t336 (t335 k);
      if e == 0 then 1
      else if k == 6 then t341 n t e (d + 1) p b z
      else if (if d == 0 then k0 else 1) == 1 then t341 n t e (if k == 7 then d - 1 else d) p b z
      else if t338 t i e == 1 then t340 p b z
      else if (if v == 0 then k0 else 1) == 1 then
        if (if v == p then (if 2 < p then (if t337 k == b then k0 else 1) else 0) else 0) == 1 then 1
        else t341 n t e d (if p < v then v else p) (if p < v then t337 k else b) (if 2 < v then (if v < p then 0 else t339 (bget t e)) else 0)
      else if (if t25 1 k == 1 then t2 t i e else 1) == 0 then t341 n t e d p b z
      else if p == 0 then 0 else 1
    else if d == 0 then t340 p b z else 1
-- the end of a value of kind c
def t342 (c : UInt64) (o : Buf) : Buf :=
  if c == 2 then t331 112 (t26 (t331 111 (t26 o 33)) 34) else if c == 6 then t331 112 (t26 o 34) else o
-- `go`.  s[d]: what is open; q: 1 a value starts here, 2 an operand of a condition
def t343 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, d, s, q, o => bnew
  | n + 1, t, i, d, s, q, o =>
    let v := if q == 1 then t341 16777216 t i 0 0 0 0 else 0;
    let e := t0 t i;
    let k := bget t i;
    let c := bget s d;
    let y := if c < 2 then k0 else if c < 7 then 1 else 0;
    if (v &&& 7) == 1 then bnew
    else if (if (v &&& 7) == 0 then k0 else 1) == 1 then t343 n t i (d + 1) (t70 3 s d (v &&& 7)) 2 (t26 (if v < 8 then t26 o 115 else o) 32)
    else if i < bsize t then
      if e == 0 then bnew
      else if (if y == 1 then t338 t i e else 0) == 1 then t343 n t i (d - 1) s 0 (t342 c o)
      else if k == 6 then t343 n t e (d + 1) (t70 3 s d (if q == 2 then 8 else 7)) (if q == 2 then 2 else 1) (t26 o 6)
      else if k == 7 then (if (if c == 7 then k1 else if c == 8 then 1 else 0) == 1 then t343 n t e (d - 1) s 0 (t26 o 7) else bnew)
      else if k == 32 then t343 n t e (d + 1) (t70 3 s d 1) 2 (t26 o 32)
      else if k == 33 then (if c == 1 then t343 n t e (d - 1) s 1 (t26 o 33) else bnew)
      else
        let j := t335 k;
        if (if (if c == 3 then j else if c == 4 then j + 1 else 0) == 65 then t341 16777216 t e 0 0 0 0 &&& 7 else 1) == 0 then
          t343 n t e d (bset s d (c + 2)) 0 (if c == 3 then t26 (t331 111 (t26 o 33)) 34 else t26 o 33)
        else
          t343 n t e d s (if (if k == 9 then k1 else if k == 19 then 1 else if k == 34 then 1 else if k == 13 then 1 else if k == 15 then 1 else if k == 102 then 1 else 0) == 1 then 1
            else if 1 < t336 j then 2 else 0) (if (if 76 < k then (if k < 84 then k1 else 0) else 0) == 1 then t26 o j else t6 16777216 t i e o)
    else if y == 1 then t343 n t i (d - 1) s 0 (t342 c o)
    else if d == 0 then o else bnew
def t353 (t : Buf) : Buf :=
  let o := t343 50331648 t 0 0 (t26 bnew 0) 0 bnew;
  if (if bsize o < 16777216 then bsize o else 0) == 0 then bnew
  else
    let p := if (if bsize t < bsize o then (if bget t 0 == 107 then (if bget t 3 == 37 then k0 else 1) else 1) else 0) == 1 then t6 16777216 o 0 (bsize o) (t332 bnew) else o;
    if bsize p < 16777216 then p else bnew
-- the scan before it, for speed: 1 if every comparison stands in the condition of an `if` (`ValSpec.noVal`), so that nothing changes.  z: what is open, two bits each, the innermost
-- one lowest: 1 a condition, 2 a parenthesis, 3 a parenthesis in a condition (more than 30: 0); q as in `t343`
def t350 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, z, q => 0
  | n + 1, t, i, z, q =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then 0
      else if k == 14 then t350 n t e z 0
      else if k == 6 then (if z < 1152921504606846976 then t350 n t e (4 * z + (if q == 2 then 3 else 2)) (if q == 2 then 2 else 1) else 0)
      else if k == 7 then (if 1 < (z &&& 3) then t350 n t e (z >>> 2) 0 else 0)
      else if k == 32 then (if z < 1152921504606846976 then t350 n t e (4 * z + 1) 2 else 0)
      else if k == 33 then
        (if (z &&& 3) == 1 then
          let y := z >>> 2;
          let c := y &&& 3;
          if c == 1 then 0 else t350 n t e (if c == 3 then y - 1 else y) 1
        else 0)
      else if (if k == 20 then k1 else if k == 23 then 1 else if 59 < k then (if k < 67 then 1 else 0) else 0) == 1 then
        (if (z &&& 1) == 1 then t350 n t e z (if 63 < k then 2 else 0) else 0)
      else if 76 < k then 0
      else if (if k == 9 then k1 else if k == 13 then 1 else if k == 15 then 1 else if k == 19 then 1 else if k == 34 then 1 else 0) == 1 then (if (z &&& 1) == 1 then 0 else t350 n t e z 1)
      else t350 n t e z 0
    else if z == 0 then 1 else 0
def t344 (t : Buf) : Buf := if t350 16777216 t 0 0 0 == 1 then t else t353 t

def t128 (t : Buf) : Buf := t20 (t41 (t344 (t30 (t152 (t127 t)))))

-- dotted names, brackets (DotSpec).  1: at i a name with its dots, then `with`
def t160 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    let e := t0 t i;
    if bget t i == 14 then
      if e == 0 then 0 else if bget t e == 55 then t160 n t (e + 1) else t3 t e (t0 t e)
    else 0

-- n words of 9 bits, packed in a
def t260 : Nat → UInt64 → Buf → Buf
  | 0, a, o => o
  | n + 1, a, o => t260 n (a >>> 9) (t26 o (a &&& 511))

-- the first n characters of the name at i, packed
def t258 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => a
  | n + 1, t, i, a => if bget t i == 1 then t258 n t (i + 2) (a * 256 + bget t (i + 1)) else a

-- the name from i to e is `Option` (1), `none` (2), `some` (3), another one (0)
def t360 (t : Buf) (i e : UInt64) : UInt64 :=
  if e == i + 10 then
    let v := t258 4 t (i + 1) 0;
    if v == 1852796517 then 2 else if v == 1936682341 then 3 else 0
  else if e == i + 14 then (if t258 6 t (i + 1) 0 == 87344407998318 then 1 else 0) else 0

-- the name [i, e) as one token (`DotSpec.opt`)
def t361 (t : Buf) (i e : UInt64) (o : Buf) : Buf :=
  let y := t360 t i e;
  if y == 0 then t6 16777216 t i e o else if y == 1 then t26 o 121 else t6 16777216 t (i + 1) e (t260 7 828705143814095374 o)

-- a field's type in a constructor, one word or name at i: the position after it (0: reject)
def t362 (t : Buf) (i : UInt64) (o : Buf) : UInt64 × Buf :=
  let k := bget t i;
  let e := t0 t i;
  if k == 14 then (if e == 0 then 0 else if t360 t i e == 1 then 0 else e, t6 16777216 t i e o)
  else if k == 3 then (e, t26 o 3) else if k == 38 then (e, t26 o 38) else if k == 113 then (e, t330 o) else (0, o)
-- the same, also after `Option`
def t363 (t : Buf) (i : UInt64) (o : Buf) : UInt64 × Buf :=
  if (if bget t i == 14 then t360 t i (t0 t i) else 0) == 1 then t362 t (t0 t i) (t26 o 121) else t362 t i o

-- the names `a b :` from i on of the constructor [s, e), field k first, as `a c@k b c@k+1 :`: the position after them (0: reject), the next k
def t364 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 × UInt64 × Buf
  | 0, t, s, e, k, i, o => (0, k, o)
  | n + 1, t, s, e, k, i, o =>
    let j := t0 t i;
    if bget t i == 8 then (i + 1, k, t26 o 8)
    else if (if bget t i == 14 then if j == 0 then 0 else if k < 10 then 1 - t4 t i j else 0 else 0) == 1 then
      t364 n t s e (k + 1) j (t26 (t26 (t26 (t26 (t26 (t6 16777216 t s (e - 1) (t6 16777216 t i j o)) 1) 64) 1) (48 + k)) 0)
    else (0, k, o)
-- its groups `( a b : T ) …` from i on: the position after them (0: reject)
def t365 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, s, e, k, i, o => (0, o)
  | n + 1, t, s, e, k, i, o =>
    if bget t i == 6 then
      let (j, z) := t364 16777216 t s e k (i + 1) (t26 o 6);
      let (q, o1) := z;
      let (r, o2) := t363 t j o1;
      if (if j == 0 then 0 else if q == k then 0 else if r == 0 then 0 else bget t r) == 7 then t365 n t s e q (r + 1) (t26 o2 7) else (0, o2)
    else (i, o)

-- `| red | rect (w h : T) …` from i on: the position after it (0: reject), the constructors at the end of o
def t326 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, i, o => (0, o)
  | n + 1, t, i, o =>
    let e := t0 t (i + 1);
    if bget t i == 18 then
      if (if e == 0 then 0 else bget t (i + 1)) == 14 then
        let (j, r) := t365 16777216 t (i + 1) e 1 e (t6 16777216 t (i + 1) e o);
        if j == 0 then (0, r) else t326 n t j r
      else (0, o)
    else (i, o)

-- a word above a and below b occurs from i on
def t333 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, a, b => 0
  | n + 1, t, i, a, b =>
    if i < bsize t then
      if t0 t i == 0 then 0 else if (if a < bget t i then (if bget t i < b then k1 else 0) else 0) == 1 then 1 else t333 n t (t0 t i) a b
    else 0

-- `Option`, `none` or `some` occurs from i on
def t367 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then 0 else if (if bget t i == 14 then t360 t i e else 0) == 0 then t367 n t e else 1
    else 0
-- `DotSpec.OPT`
def t366 : Buf := t260 1 7 (t260 7 54324677082120193 (t260 7 1819496924416049779 (t260 7 18506992738114566 (t260 7 3553704930500097 (t260 7 2071691975061668462 (t260 7 21919947295038570 (t260 7 3905538987662443 bnew)))))))
-- the text t goes on at i with the words b[j ..]
def t390 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, b, i, j => 0
  | n + 1, t, b, i, j => if j < bsize b then (if bget t i == bget b j then t390 n t b (i + 1) (j + 1) else 0) else 1


-- the classes after `deriving` from i on: the position after them (0: reject); z: the word in the place of `where`
def t346 : Nat → Buf → UInt64 → UInt64 → UInt64 × UInt64
  | 0, t, i, z => (0, z)
  | n + 1, t, i, z =>
    let k := bget t i;
    if (if 116 < k then (if k < 121 then k1 else 0) else 0) == 1 then
      let y := if k == 117 then 116 else if k == 118 then (if z == 116 then 116 else 118) else z;
      if bget t (i + 1) == 15 then t346 n t (i + 2) y else (i + 1, y)
    else (0, z)

-- 1: a word that starts a declaration or a scope line (`DsSpec.first`)
def t392 (k : UInt64) : UInt64 := if k - 48 < 4 then 1 else if k == 1 then 1 else if k == 105 then 1 else if k == 107 then 1 else 0
-- the enum whose name is at e: the position after it (0: reject), its text after o; d: `deriving` on constructors with fields
def t347 (t : Buf) (e : UInt64) (o : Buf) : UInt64 × Buf :=
  let a := t0 t e;
  if (if bget t e == 14 then a else 0) == 0 then (0, o)
  else
    let b := if bget t a == 106 then a + 1 else a;
    let (y, r0) := t326 16777216 t b bnew;
    let (j, z) := if bget t y == 116 then t346 16777216 t (y + 1) 106 else (y, k0 + 106);
    let d := if bget t y == 116 then if bsize r0 < 16777216 then t333 16777216 r0 0 5 7 else 1 else 0;
    if (if y == 0 then 14 else if j == 0 then 14 else if d == 1 then 14 else if j < bsize t then (if t392 (bget t j) == 1 then 0 else 14) else k0) == 14 then (0, o)
    else
      let (y1, r) := t326 16777216 t b (t26 (t6 16777216 t e a (t26 o 107)) z);
      (j, r)

-- the rewrite.  q: 1 a name continues after its `.`, + 2 in the name before a `with`
def t161 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, q, o => bnew
  | n + 1, t, i, q, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if k == 14 then
        let a := i + (q &&& 1);
        if bget t e == 55 then t161 n t (e + 1) (q ||| 1) (t26 (t26 (if (if a == i then t360 t i e else 0) == 1 then t260 5 7628005835278 o else t6 16777216 t a (e - 1) o) 1) 46)
        else t161 n t (if q < 2 then e else t0 t e) 0 (if a == i then t361 t a e o else t6 16777216 t a e o)
      else if q == 0 then
        if k == 107 then
          let (j, r) := t347 t e o;
          if j == 0 then bnew else t161 n t j 0 r
        else if (if k == 55 then k1 else if k == 108 then 1 else 0) == 1 then t161 n t e 1 (t26 (t26 (t26 o 14) 1) 46)
        else if (if bget t e == 55 then (if k == 3 then k1 else if k == 7 then 1 else 0) else 0) == 1 then t161 n t (e + 1) 0 (t26 (t26 o k) 55)
        else if (if bget t e == 55 then (if k == 5 then k1 else if k == 31 then 1 else if k == 101 then 1
          else if k == 103 then 1 else if 110 < k then 1 else 0) else 0) == 1 then bnew
        else if 115 < k then bnew
        else if (if 110 < k then (if k < 114 then k1 else 0) else 0) == 1 then t161 n t e 0 (if k == 113 then t330 o else t331 k o)
        else if k == 100 then
          let w := t160 16777216 t e;
          t161 n t e (w + w) (t26 (t26 o 6) (if w == 1 then 104 else 100))
        else
          let p := if k == 102 then t26 o 6 else o;
          let r := t6 16777216 t i e p;
          t161 n t e 0 (if k == 101 then t26 r 7 else if k == 103 then t26 r 7 else r)
      else bnew
    else if q == 0 then o else bnew

-- the piece of a name at i is the whole name at b: the position after it (its closing 0 or its dot), else 0
def t200 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, b => 0
  | n + 1, t, i, b =>
    if bget t b == 0 then (if bget t i == 0 then i else if bget t (i + 1) == 46 then i else 0)
    else if bget t i == 0 then 0
    else if bget t (i + 1) == bget t (b + 1) then t200 n t (i + 2) (b + 2) else 0

-- the name at i, not `_`, is one of the names from s to i, a `,` after each: 1
def t274 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, s, i => 0
  | n + 1, t, s, i =>
    if s < i then (if t17 16777216 t s (t0 t s) i == 1 then 1 - t4 t i (t0 t i) else t274 n t (t0 t s + 1) i) else 0

-- the names `a , b , … ⟩ =>` from i on, the first at s, of the fields from k on, as `let a := @$.1 ; let b := @$.2$ ;`; the position after them (0: reject)
def t275 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, s, i, k, o => (0, o)
  | n + 1, t, s, i, k, o =>
    let j := t0 t i;
    let q := bget t j;
    if (if bget t i == 14 then if j == 0 then 0 else if k < 10 then if t274 16777216 t s i ||| t125 t i == 0 then (if q == 15 then q else if q == 103 then bget t (j + 1) else 0) else 0 else 0 else 0) == (if q == 15 then q else 19) then
      let o1 := t26 (t26 (t26 (t260 7 19281113214360585 (t6 16777216 t i j (t26 o 2))) 46) 1) (48 + k);
      if q == 15 then t275 n t s (j + 1) (k + 1) (t26 (t26 o1 0) 13)
      else (j + 2, t260 4 1744848897 o1)
    else (0, o)

-- a number after a `.` becomes a name of one digit; `| ⟨ a , b ⟩ => …` becomes `| @$ => let a := @$.1 ; let b := @$.2$ ; …`
def t163 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => bnew
  | n + 1, t, i, o =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then bnew
      else if (if bget t i == 55 then bget t e else 0) == 5 then
        let b := bget t (e + 1);
        if (if t0 t e == 0 then 1 else if b == 0 then 1 else if b < 10 then bget t (e + 2) ||| bget t (e + 3) ||| bget t (e + 4) ||| bget t (e + 5) ||| bget t (e + 6) |||
          bget t (e + 7) ||| bget t (e + 8) else 1) == 0 then t163 n t (e + 9) (t26 (t26 (t26 (t26 (t26 o 55) 14) 1) (48 + b)) 0)
        else bnew
      else if (if bget t i == 18 then bget t e else 0) == 102 then
        let (j, r) := t275 16777216 t (e + 1) (e + 1) 1 (t26 (t26 (t260 6 1266714704878610 o) 0) 19);
        if j == 0 then bnew else t163 n t j r
      else t163 n t e (t6 16777216 t i e o)
    else o

def t162 (t : Buf) : Buf :=
  let a := t163 16777216 t 0 bnew;
  if bsize a < 16777216 then
    let o := t161 16777216 a 0 0 bnew;
    if (if bsize o < 16777216 then bsize o else 0) == 0 then bnew
    else
      let q := t367 16777216 a 0;
      let p := if (if q == 1 then 1 else t333 16777216 a 0 110 114) == 1 then t6 16777216 o 0 (bsize o) (t332 (if q == 1 then t366 else bnew)) else o;
      if bsize p < 16777216 then
        if (if t333 16777216 p 0 117 119 == 1 then (if t333 16777216 p 0 78 80 == 1 then k1 else t333 16777216 p 0 82 84) else 0) == 1 then bnew else p
      else bnew
  else bnew

-- no dot in the name at i
def t201 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if bget t i == 0 then 1 else if bget t (i + 1) == 46 then 0 else t201 n t (i + 2)

-- the end of the piece of a name at i: its closing 0 or its dot
def t263 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if bget t i == 0 then i else if bget t (i + 1) == 46 then i else t263 n t (i + 2)

-- the characters of the name at i, without the closing 0
def t207 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o => if bget t i == 0 then o else t207 n t (i + 2) (t26 (t26 o (bget t i)) (bget t (i + 1)))

-- the position after the `)` that closes the innermost of d + 1 open `(`, from i on (0: there is none)
def t164 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, d => 0
  | n + 1, t, i, d =>
    let q := bget t i;
    let j := t0 t i;
    if i < bsize t then
      if j == 0 then 0 else if q == 6 then t164 n t j (d + 1)
      else if q == 7 then (if d == 0 then j else t164 n t j (d - 1)) else t164 n t j d
    else 0

-- the position after the first `def` from i on whose name is the piece at b, or 0
def t165 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, b => 0
  | n + 1, t, i, b =>
    let j := t0 t i;
    if i < bsize t then
      if j == 0 then 0
      else if (if bget t i == 1 then if bget t j == 14 then if t0 t j == 0 then 0 else t200 16777216 t b (j + 1) else 0 else 0) == 0 then t165 n t j b
      else t0 t j
    else 0

-- the token before the first `:=` or `|` from i on (l: the token before i), or 0
def t166 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, l => 0
  | n + 1, t, i, l =>
    let q := bget t i;
    let j := t0 t i;
    if i < bsize t then (if j == 0 then 0 else if q == 9 then l else if q == 18 then l else t166 n t j i) else 0

-- a name that starts with the structure of the expression at i (a guess; 0: none)
def t167 (t : Buf) (i : UInt64) : UInt64 :=
  if bget t i == 14 then
    if t0 t i == 0 then 0 else if t201 16777216 t (i + 1) == 0 then i
    else
      let j := t165 16777216 t 0 (i + 1);
      let l := if j == 0 then j else t166 16777216 t j 0;
      if l == 0 then 0 else if bget t l == 14 then l else 0
  else 0

-- the name `@T@x`; T: the first piece of the name at i, x: the name at j
def t168 (t : Buf) (i j : UInt64) (o : Buf) : Buf :=
  t26 (t207 16777216 t (j + 1) (t26 (t26 (t6 16777216 t (i + 1) (t263 16777216 t (i + 1)) (t26 (t26 (t26 o 14) 1) 64)) 1) 64)) 0

-- the end of a field's type at i (`PrjSpec.fty`)
def t368 (t : Buf) (i : UInt64) : UInt64 :=
  let j := t0 t i;
  if (if j == 0 then 0 else if bget t i == 37 then 1 else if bget t i == 121 then 1 else 0) == 1 then (if j < bsize t then t0 t j else 0) else j

-- the end of the fields `x : U` from i on
def t270 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i =>
    let j := t0 t i;
    let k := t368 t (j + 1);
    if (if bget t i == 14 then if j == 0 then 0 else bget t j else 0) == 8 then
      if j + 1 < bsize t then (if k == 0 then i else t270 n t k) else i
    else i

-- their defs `def @T@x ( $ : T ) : U := $.x`; T: the name from x to y
def t271 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, x, y, i, e, o => o
  | n + 1, t, x, y, i, e, o =>
    if i < e then
      let j := t0 t i;
      let k := t368 t (j + 1);
      let o1 := t6 16777216 t x y (t260 6 281479808818182 (t168 t x i (t26 o 1)));
      let o2 := t6 16777216 t (j + 1) k (t26 (t26 o1 7) 8);
      t271 n t x y k e (t26 (t207 16777216 t (i + 1) (t260 6 1618554667670537 o2)) 0)
    else o

-- the name `%k`, the number k
def t280 (k : UInt64) (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 o 14) 1) 37) 1) k) 0
def t281 (k : UInt64) (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 o 5) k) 0) 0) 0) 0) 0) 0) 0
-- the n characters of a name at i are those packed in a, and then it ends
def t284 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => if i < bsize t then (if bget t i == 0 then 1 else 0) else 0
  | n + 1, t, i, a => if bget t i == 1 then (if bget t (i + 1) == a &&& 255 then t284 n t (i + 2) (a >>> 8) else 0) else 0

-- the rewrite from i on
def t169 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => bnew
  | n + 1, t, i, o =>
    let q := bget t i;
    let j := t0 t i;
    if i < bsize t then
      if j == 0 then bnew
      else if (if q == 7 then bget t j else 0) == 55 then
        let k := t0 t (j + 1);
        if bget t (j + 1) == 14 then (if k == 0 then bnew else t169 n t k (t26 (t26 o 7) 7)) else bnew
      else if q == 6 then
        let e := t164 16777216 t j 0;
        if (if e == 0 then 0 else bget t e) == 55 then
          let x := if bget t (e + 1) == 14 then t0 t (e + 1) else 0;
          let p := t167 t j;
          if x == 0 then bnew else if t284 7 t (e + 2) 15890615721357172 == 1 then t169 n t j (t26 (t280 99 (t26 o 6)) 6)
          else if t284 8 t (e + 2) 3762322555740188532 == 1 then t169 n t j (t26 (t280 100 (t26 o 6)) 6)
          else if p == 0 then bnew else t169 n t j (t26 (t168 t p (e + 1) (t26 o 6)) 6)
        else t169 n t j (t26 o 6)
      else if q == 105 then
        let k := t0 t j;
        if (if bget t j == 14 then if k == 0 then 0 else bget t k else 0) == 106 then
          let e := t270 16777216 t (k + 1);
          t169 n t e (t271 16777216 t j k (k + 1) e (t6 16777216 t i e o))
        else bnew
      else t169 n t j (t6 16777216 t i j o)
    else o

-- no `) .`: 1
def t272 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    let j := t0 t i;
    if i < bsize t then (if j == 0 then 0 else if (if bget t i == 7 then bget t j else 0) == 55 then 0 else t272 n t j) else 1

-- the projections `( f a ) . x` (PrjSpec)
def t273 (t : Buf) : Buf :=
  if t272 16777216 t 0 == 1 then t
  else
    let o := t169 16777216 t 0 bnew;
    if bsize o < 16777216 then o else bnew

-- the two stages for dots, with one scan before them, for speed: no `.` token and no word over 98, so nothing changes (`DotSpec.plain`)
def t351 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      let k := bget t i;
      if k == 55 then 0 else if 98 < k then 0
      else
        let e := t0 t i;
        if e == 0 then 0 else if (if k == 14 then t360 t i e else 0) == 0 then t351 n t e else 0
    else 1
def t352 (t : Buf) : Buf := if t351 16777216 t 0 == 1 then t else t273 (t162 t)

/-! The LIST stage (`t309`; specification `LstSpec.lst`, Nano/Lexer/LstSpec.lean): a def that takes a list apart (`| [] =>`, `| b :: t =>`) becomes a def that counts, over
`%n` (how many are left), `%x` (the list), `%i` (the index).  In a clause `w` has the ranges of the names x (0, 1), b (2, 3) and t (4, 5), the range [0, 0) for none.  `s` has three words for
each def over a list: its name's range, and how many parameters come before the list. -/

-- 1: no `::`, 2: there is one, 0: malformed
def t279 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then (if t0 t i == 0 then 0 else if bget t i == 86 then 2 else t279 n t (t0 t i)) else 1




-- 1: [x, y) is a name other than `_`
def t282 (t : Buf) (x y : UInt64) : UInt64 := if x < y then 1 - t4 t x y else 0
-- `LstSpec.hid`: the name [x, y) stands at i, alone or with a dot behind it
def t283 (t : Buf) (x y i : UInt64) : UInt64 :=
  if (if t282 t x y == 1 then t17 16777216 t x (y - 1) i else 0) == 1 then
    let e := i + (y - 1 - x);
    if e < bsize t then (if bget t e == 0 then 1 else if bget t (e + 1) == 46 then 1 else 0) else 0
  else 0

-- `LstSpec.toU`: at i stands `b.toUInt64`, b the name [x, y)
def t285 (t : Buf) (x y i : UInt64) : UInt64 :=
  if (if t282 t x y == 1 then t17 16777216 t x (y - 1) i else 0) == 1 then
    let e := i + (y - 1 - x);
    if (if bget t e == 1 then bget t (e + 1) else 0) == 46 then t284 8 t (e + 2) 3762322555740188532 else 0
  else 0

-- `LstSpec.skip`: the position after j arguments from i on (0: something else stands there)
def t286 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, j => 0
  | n + 1, t, i, j =>
    if j == 0 then i
    else if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then 0
      else if (if k == 14 then k1 else if k == 5 then 1 else if k == 43 then 1 else 0) == 1 then t286 n t e (j - 1)
      else if k == 6 then
        let c := t164 16777216 t e 0;
        if c == 0 then 0 else t286 n t c (j - 1)
      else if (if k == 30 then bget t e else 0) == 31 then t286 n t (e + 1) (j - 1)
      else 0
    else 0

-- 1 + the number behind the name [i, e) in s, from p on (0: it is not there)
def t287 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, s, p, i, e => 0
  | n + 1, t, s, p, i, e =>
    if p < bsize s then (if t150 t (bget s p) (bget s (p + 1)) i e == 1 then bget s (p + 2) + 1 else t287 n t s (p + 3) i e) else 0

-- 1: at i stands one of the three names of w
def t288 (t w : Buf) (i : UInt64) : UInt64 :=
  if t283 t (bget w 0) (bget w 1) i == 1 then 1 else if t283 t (bget w 2) (bget w 3) i == 1 then 1 else t283 t (bget w 4) (bget w 5) i

-- `LstSpec.body`: the words [i, e); q: where the lists of the d open calls stand
def t289 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, s, w, e, i, q, d, o => bnew
  | n + 1, t, s, w, e, i, q, d, o =>
    if i < e then
      let j := t0 t i;
      if j == 0 then bnew
      else if (if d == 0 then k1 else if bget q (d - 1) == i then 0 else 1) == 0 then
        if (if t282 t (bget w 4) (bget w 5) == 1 then t150 t i j (bget w 4) (bget w 5) else 0) == 1 then
          t289 n t s w e j q (d - 1) (t26 (t281 1 (t26 (t280 105 (t26 (t280 120 (t280 110 o)) 6)) 10)) 7)
        else if (if bget t i == 14 then (if t288 t w i == 1 then 1 else t287 16777216 t s 0 i j) else 1) == 0 then
          t289 n t s w e j q (d - 1) (t281 0 (t6 16777216 t i j (t26 (t6 16777216 t i j (t26 (t26 o 6) 39)) 7)))
        else bnew
      else if bget t i == 14 then
        if t285 t (bget w 2) (bget w 3) i == 1 then t289 n t s w e j q d (t26 (t280 105 (t280 120 (t26 (t26 o 6) 40))) 7)
        else if (if t282 t (bget w 2) (bget w 3) == 1 then t150 t i j (bget w 2) (bget w 3) else 0) == 1 then t289 n t s w e j q d (t26 (t26 (t280 105 (t280 120 (t26 (t26 (t280 98 (t26 o 6)) 6) 40))) 7) 7)
        else if (if t282 t (bget w 4) (bget w 5) == 1 then t150 t i j (bget w 4) (bget w 5) else 0) == 1 then
          t289 n t s w e j q d (t26 (t26 (t281 1 (t26 (t280 105 (t26 (t280 120 (t280 110 (t280 114 (t26 o 6)))) 6)) 10)) 7) 7)
        else if t288 t w i == 1 then bnew
        else
          let l := t287 16777216 t s 0 i j;
          if l == 0 then t289 n t s w e j q d (t6 16777216 t i j o)
          else
            let p := t286 16777216 t j (l - 1);
            if p == 0 then bnew else if p < e then t289 n t s w e j (t18 q d p) (d + 1) (t6 16777216 t i j o) else bnew
      else t289 n t s w e j q d (t6 16777216 t i j o)
    else o

-- `LstSpec.pre`: the names with a `,` behind them from i on: how many (c before i), and where they end
def t290 : Nat → Buf → UInt64 → UInt64 → UInt64 × UInt64
  | 0, t, i, c => (c, i)
  | n + 1, t, i, c =>
    let e := t147 t i;
    if (if e == 0 then 0 else if bget t i == 14 then bget t e else 0) == 15 then t290 n t (e + 1) (c + 1) else (c, i)

-- `LstSpec.okN`: 1: the token at i may be bound in a pattern
def t291 (t : Buf) (i : UInt64) : UInt64 :=
  let e := t147 t i;
  if (if e == 0 then 0 else if bget t i == 14 then t201 16777216 t (i + 1) else 0) == 1 then (if t125 t i == 1 then 0 else if t2 t i e == 1 then 0 else if t3 t i e == 1 then 0 else 1) else 0

-- `LstSpec.clause` with the pattern of the list at [r, a), b at [b, c), t at [u, v): 0 rejected, 1 the clause of `[]`, 2 that of `b :: t`
def t294 (t s : Buf) (x y z p r e b c u v a : UInt64) (o : Buf) : UInt64 × Buf :=
  if (if bget t a == 19 then k1 else if z == 1 then (if bget t a == 15 then 1 else 0) else 0) == 1 then
    let w := t26 (t26 (t26 (t26 (t26 (t26 bnew x) y) b) c) u) v;
    let o1 := t289 16777216 t s w r p bnew 0 o;
    if bsize o1 == 0 then (0, o1)
    else
      let o2 := if v == 0 then t281 0 o1 else t281 1 (t26 (t280 110 o1) 10);
      let o3 := if z == 1 then t280 105 (t26 (t280 120 (t26 o2 15)) 15) else o2;
      let o4 := t289 16777216 t s w e a bnew 0 o3;
      if bsize o4 == 0 then (0, o4) else (if v == 0 then 1 else 2, o4)
  else (0, o)
-- the clause [p, e)
def t293 (t s : Buf) (x y z j p e : UInt64) (o : Buf) : UInt64 × Buf :=
  let (c, r) := t290 16777216 t p 0;
  if c == j then
    if (if bget t r == 30 then bget t (r + 1) else 0) == 31 then t294 t s x y z p r e 0 0 0 0 (r + 2) o
    else
      let b := t147 t r;
      let v := t147 t (b + 1);
      if (if t291 t r == 1 then (if bget t b == 86 then t291 t (b + 1) else 0) else 0) == 1 then
        (if (if t150 t r b (b + 1) v == 1 then t4 t r b else 1) == 1 then t294 t s x y z p r e r b (b + 1) v v o else (0, o))
      else (0, o)
  else (0, o)
-- `LstSpec.both`
def t295 (t s : Buf) (x y z j p e : UInt64) (o : Buf) : Buf :=
  let u := t140 16777216 t p 18 0;
  if (if u == 0 then 0 else bget t u) == 18 then
    let (a, o1) := t293 t s x y z j p u o;
    if a == 0 then bnew
    else
      let (c, o2) := t293 t s x y z j (u + 1) e (t26 o1 18);
      if c == 0 then bnew else if a == c then bnew else o2
  else bnew

-- `LstSpec.bnds`, the type at [a, b); `LstSpec.mat`
def t296 (t : Buf) (a b : UInt64) (o : Buf) : Buf :=
  t26 (t26 (t26 (t280 105 (t26 (t26 (t6 16777216 t a b (t26 (t280 120 (t26 (t26 (t26 (t26 (t280 110 (t26 o 6)) 8) 35) 7) 6)) 8)) 7) 6)) 8) 3) 7
def t297 (o : Buf) : Buf := (t260 4 2415972353 (t260 7 2089712627182469646 (t280 110 (t260 6 7146985751156 (t260 7 21427365951577097 o)))))
-- `LstSpec.lty`: the end of the list type at i, if the word z comes after it (else 0)
def t298 (t : Buf) (i z : UInt64) : UInt64 :=
  if (if bget t i == 37 then (if bget t (i + 1) == 38 then bget t (i + 2) else 0) else 0) == z then i + 2
  else if (if bget t i == 4 then bget t (i + 1) else 0) == z then i + 1 else 0
-- `LstSpec.names` of [i, e), and c
def t299 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, e, c => c
  | n + 1, t, i, e, c =>
    if i < e then
      let j := t147 t i;
      if j == 0 then c
      else t299 n t j e (if (if bget t i == 14 then (if bget t j == 14 then 8 else bget t j) else 0) == 8 then c + 1 else c)
    else c
-- `LstSpec.grp`: x at [x, y), g: the last group so far
def t300 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, i, e, g => g
  | n + 1, t, x, y, i, e, g =>
    if i < e then
      let j := t147 t i;
      if j == 0 then g
      else
        let u := j + (y - x);
        t300 n t x y j e (if (if bget t i == 6 then (if t17 16777216 t x y j == 1 then (if bget t u == 8 then t298 t (u + 1) 7 else 0) else 0) else 0) == 0 then g else i)
    else g
-- `LstSpec.arrs`: the position after j types from i on (0: none)
def t301 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, j => 0
  | n + 1, t, i, j =>
    if j == 0 then i
    else
      let u := t140 16777216 t i 17 0;
      if (if u == 0 then 0 else bget t u) == 17 then t301 n t (u + 1) (j - 1) else 0

-- `LstSpec.eqn`: the name at [a, r), its def [r, e), c the `:`, b the first `|`, j: the list's place in the clauses.  The new s and o (empty: rejected)
def t302 (t : Buf) (a r e c b j : UInt64) (s o : Buf) : Buf × Buf :=
  let u := t301 16777216 t (c + 1) j;
  let l := if u == 0 then 0 else t298 t u 17;
  let v := if l == 0 then 0 else t140 16777216 t (l + 1) 17 0;
  if v == 0 then (s, bnew)
  else if u < b then
    if (if j == 0 then (if v < b then k0 else 1) else 0) == 1 then
      let s1 := t26 (t26 (t26 s a) r) (t299 16777216 t r c 0);
      let o1 := t295 t s1 0 0 0 0 (b + 1) e (t297 (t6 16777216 t (l + 1) b (t26 (t296 t u l (t6 16777216 t r c o)) 8)));
      (s1, o1)
    else if c == r then
      let s1 := t26 (t26 (t26 s a) r) j;
      let o1 := t295 t s1 0 0 1 j (b + 1) e (t26 (t6 16777216 t l b (t26 (t26 (t6 16777216 t u l (t26 (t26 (t6 16777216 t r u o) 35) 17)) 17) 3)) 18);
      (s1, o1)
    else (s, bnew)
  else (s, bnew)
-- `LstSpec.mtc`: g: the `:=`, x at [x, y), b after the first `|`
def t303 (t : Buf) (a r e g x y b : UInt64) (s o : Buf) : Buf × Buf :=
  let h := if t201 16777216 t (x + 1) == 1 then (if t4 t x y == 1 then 0 else t300 16777216 t x y r g 0) else 0;
  let u := h + (y - x) + 2;
  let l := if h == 0 then 0 else t298 t u 7;
  if l == 0 then (s, bnew)
  else
    let o1 := t289 16777216 t s (t26 (t26 (t26 (t26 (t26 (t26 bnew x) y) 0) 0) 0) 0) g (l + 1) bnew 0 (t296 t u l (t6 16777216 t r h o));
    if bsize o1 == 0 then (s, bnew)
    else
      let s1 := t26 (t26 (t26 s a) r) (t299 16777216 t r h 0);
      let o2 := t295 t s1 x y 0 0 b e (t297 o1);
      (s1, o2)
-- `LstSpec.scr`: the position after `:= match x with |` at e (0: something else stands there)
def t304 (t : Buf) (e : UInt64) : UInt64 :=
  let m := if bget t e == 9 then t147 t (e + 1) else 0;
  if (if m == 0 then 0 else t2 t (e + 1) m) == 1 then
    let y := t147 t m;
    let w := if y == 0 then 0 else t147 t y;
    if w == 0 then 0 else if (if bget t m == 14 then (if t3 t y w == 1 then bget t w else 0) else 0) == 18 then w + 1 else 0
  else 0
-- `LstSpec.isLP`
def t306 (t : Buf) (i : UInt64) : UInt64 :=
  if (if bget t i == 30 then bget t (i + 1) else 0) == 31 then 1
  else
    let j := t147 t i;
    if (if j == 0 then 0 else bget t j) == 86 then 1 else 0
-- `LstSpec.form`: 0 rejected, 1 no def over a list, 2 its words are written; s and o
def t305 (t : Buf) (a r e : UInt64) (s o : Buf) : UInt64 × (Buf × Buf) :=
  let g := t140 16777216 t r 9 0;
  let c := t140 16777216 t r 8 0;
  let b := if c == 0 then 0 else if bget t c == 8 then t140 16777216 t (c + 1) 18 0 else bsize t;
  if (if g == 0 then g else b) == 0 then (0, (s, o))
  else if (if g < b then 0 else if b < e then bget t b else 0) == 18 then
    let (j, q) := t290 16777216 t (b + 1) 0;
    if t306 t q == 1 then
      let (s1, o1) := t302 t a r e c b j s o;
      (if bsize o1 == 0 then 0 else 2, (s1, o1))
    else (1, (s, o))
  else
    let p := if g < e then t304 t g else 0;
    if (if p == 0 then 0 else t306 t p) == 1 then
      let x := t147 t (g + 1);
      let (s1, o1) := t303 t a r e g x (t147 t x) p s o;
      (if bsize o1 == 0 then 0 else 2, (s1, o1))
    else (1, (s, o))

-- `LstSpec.go`
def t307 : Nat → Buf → UInt64 → Buf → Buf → Buf
  | 0, t, i, s, o => bnew
  | n + 1, t, i, s, o =>
    if i < bsize t then
      let w := t26 (t26 (t26 (t26 (t26 (t26 bnew 0) 0) 0) 0) 0) 0;
      let r := if bget t i == 1 then t147 t (i + 1) else i;
      let e := if r == 0 then (if i == 0 then (if bget t i == 1 then 0 else t140 16777216 t i 1 0) else 0) else t140 16777216 t r 1 0;
      if e == 0 then bnew
      else if bget t i == 1 then
        let (k, z) := t305 t (i + 1) r e s (t6 16777216 t i r o);
        let (s1, o1) := z;
        if k == 0 then bnew
        else if k == 2 then t307 n t e s1 o1
        else
          let o2 := t289 16777216 t s1 w e r bnew 0 o1;
          if bsize o2 == 0 then bnew else t307 n t e s1 o2
      else
        let o2 := t289 16777216 t s w e i bnew 0 o;
        if bsize o2 == 0 then bnew else t307 n t e s o2
    else o

def t309 (t : Buf) : Buf :=
  let k := t279 16777216 t 0;
  if k == 1 then t
  else if k == 2 then
    let o := t307 16777216 t 0 bnew bnew;
    if bsize o < 16777216 then o else bnew
  else bnew

/-! The BUILDING stage (`t430`; specification `BldSpec.bld`, Nano/Lexer/BldSpec.lean): a def whose result is written with `::`, `++`, `[e]` gets the output so far, `%q`, and writes behind it.
Every def is copied into a buffer of its own, `t`, its name first, so nothing that is looked for stands at 0, and 0 is no position.  `s`: three numbers g, x, y, then the names of the defs that build,
one behind the other; the def itself stands at g in it (or nowhere: the end of `s`), the input's name is [x, y) in `t`.
A list or a pattern that is handed down is one word: 0, 1 none, 2 `%q`, 3 `%p`, 4 `[]`, else u * 2^32 + v for the words [u, v) (`t406`, `t408`). -/

-- k, if the name `%k` is at i
def t400 (t : Buf) (i : UInt64) : UInt64 :=
  if (if bget t i == 14 then (if bget t (i + 1) == 1 then (if bget t (i + 2) == 37 then bget t (i + 3) else 0) else 0) else 0) == 1 then
    (if i + 5 < bsize t then (if bget t (i + 5) == 0 then bget t (i + 4) else 0) else 0)
  else 0
def t401 (k : UInt64) : UInt64 := if k == 114 then 1 else if k == 98 then 1 else if k == 99 then 1 else 0
-- `BldSpec.has` of [i, e)
def t402 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, e => 0
  | n + 1, t, i, e =>
    if i < e then
      let j := t0 t i;
      let k := bget t i;
      if j == 0 then 0 else if k == 86 then 1 else if k == 87 then 1
      else if (if k == 14 then (if t400 t i == 114 then 1 else 0) else if k == 30 then (if bget t j == 31 then 0 else 1) else 0) == 1 then 1
      else t402 n t j e
    else 0
-- `BldSpec.typed` of [i, e)
def t403 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, e => 0
  | n + 1, t, i, e =>
    if i < e then
      let j := t0 t i;
      let k := bget t i;
      if j == 0 then 0 else if k == 14 then 1 else if k == 42 then 1 else if k == 6 then t401 (t400 t j)
      else if (if k == 5 then k1 else if k == 30 then 1 else if k == 31 then 1 else if k == 15 then 1 else if k == 86 then 1 else if k == 87 then 1 else 0) == 1 then t403 n t j e
      else 0
    else 0
-- 1: [i, e) are the n characters packed in a
def t436 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, e, a => if i == e then 1 else 0
  | n + 1, t, i, e, a => if i + 1 < e then (if bget t i == 1 then (if bget t (i + 1) == a &&& 255 then t436 n t (i + 2) e (a >>> 8) else 0) else 0) else 0
-- 1: [i, e) are the characters of no name, or of one of nano's own words (`BldSpec.RES`)
def t437 (t : Buf) (i e : UInt64) : UInt64 :=
  if i == e then k1 else if t436 2 t i e 25714 == 1 then 1 else if t436 3 t i e 7234924 == 1 then 1 else if t436 4 t i e 661546348 == 1 then 1 else if t436 3 t i e 7632240 == 1 then 1 else if t436 4 t i e 2003136098 == 1 then 1 else if t436 5 t i e 435845428066 == 1 then 1 else if t436 4 t i e 1952802658 == 1 then 1 else if t436 4 t i e 1952805730 == 1 then 1 else if t436 5 t i e 448613675106 == 1 then 1 else if t436 3 t i e 6714690 == 1 then 1 else 0
-- 1: the token [i, j) is `w.toUInt8`
def t404 (t : Buf) (i j : UInt64) : UInt64 :=
  if (if bget t i == 14 then (if i + 17 < j then (if bget t (j - 17) == 1 then bget t (j - 16) else 0) else 0) else 0) == 46 then (if t437 t (i + 1) (j - 17) == 1 then 0 else t284 7 t (j - 15) 15890615721357172) else 0
-- `BldSpec.nsh` from i on
def t405 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, z, a, b, p, c, d => 1
  | n + 1, t, i, z, a, b, p, c, d =>
    let j := t147 t i;
    let k := bget t i;
    let r := if p == 0 then 0 else b;
    if j == 0 then r
    else if (if d == 0 then (if k == 34 then (if c == 0 then k1 else 0) else if k == z then 1 else if k == 18 then 1 else 0) else 0) == 1 then r
    else if (if p == 2 then t2 t i j else 0) == 1 then 1
    else
      let h := bget t j;
      t405 n t j z (if (if k == 5 then h else 0) == 86 then 1 else if (if k == 5 then h else 0) == 15 then 1 else if (if k == 5 then h else 0) == 31 then 1 else a)
        (if k == 28 then (if a == 1 then 1 else b) else if k == 29 then (if a == 1 then 1 else b) else b) (if k == 87 then 2 else p)
        (if k == 32 then c + 1 else if k == 34 then (if c == 0 then 0 else c - 1) else c) (if k == 6 then d + 1 else if k == 7 then (if d == 0 then 0 else d - 1) else d)
-- `BldSpec.isE`
def t406 (t : Buf) (i : UInt64) : UInt64 :=
  let j := t147 t i;
  if j == 0 then 0 else if bget t i == 5 then 1
  else if bget t i == 6 then (if t400 t j == 98 then 1 else if t400 t j == 99 then 1 else 0)
  else t404 t i j
-- `BldSpec.simple`: its words behind o, and where it ends (0: it is none)
def t407 (t : Buf) (i : UInt64) (o : Buf) : UInt64 × Buf :=
  let j := t147 t i;
  if j == 0 then (0, o)
  else if bget t i == 5 then (j, t6 16777216 t i j o)
  else if t404 t i j == 1 then (j, t26 (t6 16777216 t i (j - 17) o) 0)
  else if (if bget t i == 6 then (if t400 t j == 99 then 98 else t400 t j) else 0) == 98 then
    let c := t164 16777216 t j 0;
    (c, if c == 0 then o else t6 16777216 t (j + 6) (c - 1) o)
  else (0, o)
-- the list q
def t408 (t : Buf) (q : UInt64) (o : Buf) : Buf :=
  if q == 2 then t280 113 o else if q == 3 then t280 112 o else if q == 4 then t26 (t26 o 30) 31 else t6 16777216 t (q >>> 32) (q &&& 4294967295) o
-- `let q :=`; the words p that a sequence behind q ends with: none (0), `let q :=` (1), or `let p :=`
def t409 (t : Buf) (q : UInt64) (o : Buf) : Buf := t26 (t408 t q (t26 o 2)) 9
def t411 (t : Buf) (q p : UInt64) (o : Buf) : Buf := if p == 0 then o else t409 t (if p == 1 then q else p) o
-- `BldSpec.elems` from i on
def t429 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, i, o => (0, o)
  | n + 1, t, i, o =>
    let (r, o1) := t407 t i o;
    if bget t r == 31 then (r + 1, t26 o1 7) else if bget t r == 15 then t429 n t (r + 1) (t26 o1 7) else (0, o1)
-- `BldSpec.puts` from i on
def t431 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, d, o => o
  | n + 1, t, i, d, o =>
    let j := t147 t i;
    let k := bget t i;
    if j == 0 then o else if k == 31 then o
    else t431 n t j (if k == 6 then d + 1 else if k == 7 then (if d == 0 then 0 else d - 1) else d) (if (if d == 0 then k else 0) == 15 then t26 (t26 o 6) 42 else o)
-- `BldSpec.atom`, `argS`, `fnW` of the token [i, j)
def t410 (t : Buf) (i j : UInt64) : UInt64 :=
  let k := bget t i;
  if k == 14 then (if t2 t i j == 1 then 0 else if t3 t i j == 1 then 0 else 1)
  else if k == 5 then 1 else if k == 43 then 1 else if k == 111 then 1 else if k == 112 then 1 else 0
def t432 (t : Buf) (i : UInt64) : UInt64 :=
  let j := t147 t i;
  if j == 0 then 0 else if bget t i == 30 then 1 else if bget t i == 6 then 1 else t410 t i j
def t412 (t : Buf) (i j : UInt64) : UInt64 :=
  let k := bget t i;
  if k == 14 then 1 - t3 t i j else if k == 5 then 1 else if k < 39 then 0 else if k < 48 then 1 else if k == 111 then 1 else if k == 112 then 1 else 0
-- 1: the token [i, j) of t stands at p in s
def t413 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64
  | 0, s, p, t, i, j => 0
  | n + 1, s, p, t, i, j => if i < j then (if p < bsize s then (if bget s p == bget t i then t413 n s (p + 1) t (i + 1) j else 0) else 0) else 1
-- 1: it is one of the names of s from p on
def t414 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64
  | 0, s, p, t, i, j => 0
  | n + 1, s, p, t, i, j =>
    if p < bsize s then (if t413 16777216 s p t i j == 1 then 1 else let r := t0 s p; if r == 0 then 0 else t414 n s r t i j) else 0

-- `BldSpec.plus` from i on
def t416 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, z, d => 0
  | n + 1, t, i, z, d =>
    let j := t147 t i;
    let k := bget t i;
    if j == 0 then 0
    else if (if d == 0 then k else 0) == 87 then 1
    else if (if d == 0 then (if k == z then k1 else if k == 34 then 1 else if k == 18 then 1 else if k == 13 then 1 else if k == 7 then 1 else 0) else 0) == 1 then 0
    else t416 n t j z (if k == 6 then d + 1 else if k == 7 then d - 1 else d)

-- 1: a list is built before the next `;`
def t435 (t : Buf) (i : UInt64) : UInt64 :=
  let e := t140 16777216 t i 13 0;
  if e == 0 then 1 else t402 16777216 t i e
-- a `)` at r
def t434 (t : Buf) (r : UInt64) (o : Buf) : UInt64 × Buf := if bget t r == 7 then (r + 1, t26 o 7) else (0, o)
-- `BldSpec.tr`: the end of the part (0: rejected), and its words behind o; the modes m are those of the rules
def t415 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, s, m, z, q, p, i, o => (0, o)
  | n + 1, t, s, m, z, q, p, i, o =>
    let j := t147 t i;
    let k := bget t i;
    if i == 0 then (0, o)
    else if m == 4 then
      let c := if k == 18 then t140 16777216 t i 19 0 else 0;
      if (if bget t c == 19 then t402 16777216 t i c else 1) == 0 then
        let (r, o1) := t415 n t s 0 z 2 0 (c + 1) (t6 16777216 t i (c + 1) o);
        if bget t r == 18 then t415 n t s 4 z 0 0 r o1 else (r, o1)
      else (0, o)
    else if m == 8 then
      if (if k == 6 then t400 t j else 0) == 99 then
        let (r, o1) := t415 n t s 2 7 0 0 (j + 6) (t26 (t280 118 (t26 o 2)) 9);
        if bget t r == 7 then (r + 1, t26 (t280 118 (t408 t q (t26 (t409 t q (t26 o1 13)) 42))) 13) else (0, o1)
      else
        let (r, o1) := t407 t i (t408 t q (t26 (t409 t q o) 42));
        (r, t26 o1 13)
    else if m == 5 then
      let (r, o1) := t415 n t s 8 z q 0 i o;
      if bget t r == 31 then (r + 1, o1) else if bget t r == 15 then t415 n t s 5 z q 0 (r + 1) o1 else (0, o1)
    else if (if m == 1 then m else if m == 7 then 1 else 0) == 1 then
      if j == 0 then (0, o)
      else if k == 30 then
        if bget t j == 31 then (j + 1, t408 t q o)
        else t429 16777216 t j (t408 t q (t431 16777216 t j 0 (t26 (t26 o 6) 42)))
      else if k == 6 then
        if t400 t j == 114 then
          let c := t164 16777216 t j 0;
          (c, if c == 0 then o else t26 (t408 t q (t6 16777216 t (j + 6) (c - 1) (t280 108 (t26 o 6)))) 7)
        else
          let (r, o1) := t415 n t s 1 7 q 0 j (t26 o 6);
          t434 t r o1
      else if k == 32 then
        let (r, o1) := t415 n t s 2 33 0 0 j (t26 o 32);
        if r == 0 then (0, o1)
        else
          let (e, o2) := t415 n t s 1 34 q 0 (r + 1) (t26 o1 33);
          if bget t e == 34 then
            let (c, o3) := t415 n t s 1 z q 0 (e + 1) (t26 o2 34);
            (if bget t c == 87 then 0 else c, o3)
          else (0, o2)
      else if k == 42 then
        let (r, o1) := t415 n t s 7 0 q 0 j (t26 o 42);
        t415 n t s 3 0 0 0 r o1
      else if k == 14 then
        let b := if m == 7 then 0 else if t414 16777216 s 3 t i j == 1 then 1 else if t432 t j == 1 then 2 else 0;
        if b == 0 then (j, t26 (t408 t q (t6 16777216 t i j (t280 (if t150 t i j (bget s 1) (bget s 2) == 1 then 106 else 97) (t26 o 6)))) 7)
        else if b == 2 then
          let (r, o1) := t415 n t s 3 0 0 0 j (t6 16777216 t i j (t26 (t280 97 (t26 o 6)) 6));
          (r, t26 (t408 t q (t26 o1 7)) 7)
        else if (if q == 2 then 0 else t413 16777216 s (bget s 0) t i j) == 1 then (0, o)
        else
          let (r, o1) := t415 n t s 3 0 0 0 j (t6 16777216 t i j o);
          (r, t408 t q o1)
      else (0, o)
    else if (if m == 2 then 1 else if m == 3 then 1 else 0) == 1 then
      if j == 0 then (if i < bsize t then 0 else if m == 3 then i else if z == 0 then i else 0, o)
      else if (if m == 2 then k else z + 1) == z then (i, o)
      else if k == 6 then
        let (r, o1) := t415 n t s 2 7 0 0 j (t26 o 6);
        if bget t r == 7 then t415 n t s m z 1 0 (r + 1) (t26 o1 7) else (0, o1)
      else if k == 30 then
        if bget t j == 31 then t415 n t s m z 1 0 (j + 1) (t26 (t26 o 30) 31)
        else
          let (r, o1) := t415 n t s 1 z 4 0 i o;
          t415 n t s m z 1 0 r o1
      else
        let b := if k == 14 then t414 16777216 s 3 t i j else 0;
        if m == 3 then (if t410 t i j == 1 then (if b == 1 then (0, o) else t415 n t s 3 z 1 0 j (t6 16777216 t i j o)) else (i, o))
        else if (if k == 7 then k1 else if k == 86 then 1 else if k == 87 then 1 else if k == 31 then 1 else if k == 2 then t435 t j else 0) == 1 then (0, o)
        else if b == 1 then
          if (if q == 0 then t413 16777216 s (bget s 0) t i j else 1) == 1 then (0, o)
          else
            let (r, o1) := t415 n t s 3 0 0 0 j (t6 16777216 t i j (t26 o 6));
            t415 n t s 2 z 1 0 r (t26 (t26 (t26 o1 30) 31) 7)
        else if (if (if q == 0 then k else 0) == 14 then bget t j else 0) == 87 then
          let (r, o1) := t415 n t s 1 z (i * 4294967296 + j) 0 (j + 1) (t26 o 6);
          t415 n t s 2 z 1 0 r (t26 o1 7)
        else t415 n t s 2 z (if t412 t i j == 1 then 1 else 0) 0 j (t6 16777216 t i j o)
    else if j == 0 then (0, o)
    else
      let h := if m == 0 then (if k == 2 then 1 else if k == 32 then 2 else if t2 t i j == 1 then 3 else if t405 16777216 t i z 0 0 0 0 0 == 1 then 4 else 0) else 0;
      if h == 0 then
        if t406 t i == 1 then
          let (r, o1) := t415 n t s 8 z q 0 i o;
          if bget t r == 86 then t415 n t s m z q p (r + 1) o1 else (0, o1)
        else if (if k == 30 then (if bget t j == 31 then 0 else 1) else 0) == 1 then
          let (r, o1) := t415 n t s 5 z q 0 j o;
          if r == 0 then (0, o1) else if bget t r == 87 then t415 n t s m z q p (r + 1) o1 else (r, t408 t q (t411 t q p o1))
        else
          let b := if k == 6 then (if t400 t j == 114 then 0 else 1) else 0;
          if t416 16777216 t i z 0 == 1 then
            let (r, o1) := if b == 1 then t415 n t s 6 7 q 1 j o else t415 n t s 1 z q 0 i (t409 t q o);
            let e := if b == 1 then (if bget t r == 7 then r + 1 else 0) else r;
            if bget t e == 87 then t415 n t s m z q p (e + 1) (t26 o1 13) else (0, o1)
          else if (if m == 0 then b else 0) == 1 then
            let (r, o1) := t415 n t s 0 7 2 0 j (t26 o 6);
            t434 t r o1
          else
            let (r, o1) := t415 n t s 1 z q 0 i (t411 t q p o);
            (if bget t r == 87 then 0 else r, o1)
      else if h == 1 then
        let c := t140 16777216 t j 9 0;
        let w := c + 1;
        let e := if bget t c == 9 then (if t402 16777216 t j c == 1 then 0 else t140 16777216 t w 13 0) else 0;
        let a := if e == 0 then 0 else if t405 16777216 t w 13 0 0 1 0 0 == 1 then 0 else t147 t w;
        if a == 0 then (0, o)
        else
          let x := t150 t w a (bget s 1) (bget s 2);
          let y := if x == 1 then (if bget t a == 13 then 1 else 0) else 0;
          let u := if y == 1 then 1 else t402 16777216 t w e;
          if u == 0 then
            let (r, o1) := t415 n t s 2 13 0 0 w (t6 16777216 t i w o);
            if r == 0 then (0, o1) else t415 n t s 0 z 2 0 (r + 1) (t26 o1 13)
          else if (if y == 1 then 1 else t403 16777216 t w e) == 1 then
            let b := if (if x == 1 then 0 else bget t w) == 14 then (if bget t a == 87 then 1 else 0) else 0;
            let o1 := t409 t 3 o;
            let (r, o2) := t415 n t s 6 13 3 (j * 4294967296 + c) (if b == 1 then a + 1 else w) (t26 (if b == 1 then t6 16777216 t w a o1 else t280 101 o1) 13);
            if bget t r == 13 then t415 n t s 0 z 2 0 (r + 1) (t26 o2 13) else (0, o2)
          else (0, o)
      else if h == 2 then
        let (r, o1) := t415 n t s 2 33 0 0 j (t26 o 32);
        if r == 0 then (0, o1)
        else
          let (e, o2) := t415 n t s 0 34 2 0 (r + 1) (t26 o1 33);
          if bget t e == 34 then t415 n t s 0 z 2 0 (e + 1) (t26 o2 34) else (0, o2)
      else if h == 3 then
        let (r, o1) := t415 n t s 2 18 0 0 j (t6 16777216 t i j o);
        t415 n t s 4 z 0 0 r o1
      else (0, o)
-- `BldSpec.inp`: where the input's name starts (0: none)
def t417 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, e => 0
  | n + 1, t, i, e =>
    if i < e then
      let j := t0 t i;
      if j == 0 then 0
      else if (if bget t i == 14 then (if j + 1 < e then bget t j else 0) else 0) == 8 then
        if bget t (j + 1) == 4 then 0
        else if (if bget t (j + 1) == 37 then (if j + 2 < e then bget t (j + 2) else 0) else 0) == 38 then i
        else t417 n t j e
      else t417 n t j e
    else 0
-- `BldSpec.bare` from i on, p the word before
def t418 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, p, i => 0
  | n + 1, t, x, y, p, i =>
    let j := t147 t i;
    let k := bget t j;
    if j == 0 then 0
    else if (if (if p == 9 then k1 else if p == 33 then 1 else if p == 34 then 1 else if p == 19 then 1 else if p == 13 then 1 else 0) == 1 then
        (if t150 t i j x y == 1 then (if x < y then (if j == bsize t then 1 else if k == 34 then 1 else if k == 18 then 1 else if k == 13 then 1 else 0) else 0) else 0) else 0) == 1 then 1
    else t418 n t x y (if j == i + 1 then bget t i else 0) j
-- `BldSpec.last`: behind the last `→` of [i, e) outside parentheses, or a
def t419 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, e, a => a
  | n + 1, t, i, e, a =>
    let u := t140 16777216 t i 17 0;
    if (if u == 0 then 0 else if u < e then bget t u else 0) == 17 then t419 n t (u + 1) e (u + 1) else a
-- `BldSpec.isL` of [a, b)
def t420 (t : Buf) (a b : UInt64) : UInt64 :=
  if b == a + 2 then (if bget t a == 37 then (if bget t (a + 1) == 38 then 1 else 0) else 0) else if b == a + 1 then (if bget t a == 4 then 1 else 0) else 0
-- `BldSpec.form.arms` from i on (empty: rejected)
def t421 : Nat → Buf → Buf → UInt64 → Buf → Buf
  | 0, t, s, i, o => bnew
  | n + 1, t, s, i, o =>
    let c := if bget t i == 18 then t140 16777216 t i 19 0 else 0;
    if (if t402 16777216 t i c == 1 then 0 else bget t c) == 19 then
      let (r, o1) := t415 16777216 t s 0 0 2 0 (c + 1) (t26 (t280 113 (t26 (t6 16777216 t i c o) 15)) 19);
      if r == 0 then bnew else if r == bsize t then o1 else t421 n t s r o1
    else bnew
-- `BldSpec.form`: t: the name [0, r) and the def's words; s: without this name; o: with `def` and the name.  0 rejected, else the new s (with the name, if the def gets the output) and o
def t422 (t : Buf) (r : UInt64) (s0 o : Buf) : UInt64 × (Buf × Buf) :=
  let l := bsize t;
  let e := t140 16777216 t r 9 0;
  let c := t140 16777216 t r 8 0;
  let b := if c == 0 then 0 else if c == l then l else t140 16777216 t c 18 0;
  if (if e == 0 then 0 else b) == 0 then (0, (s0, o))
  else
    let x := t417 16777216 t r (if e == l then c else e);
    let y := if x == 0 then 0 else t0 t x;
    let s := bset (bset (bset s0 0 (bsize s0)) 1 x) 2 y;
    let m := if (if t402 16777216 t r l == 1 then 1 else t418 16777216 t x y 0 r) == 1 then
        (if t284 1 t 1 109 == 1 then 2
        else if (if e < l then (if b == l then 1 else if e < b then 1 else 0) else 0) == 1 then (if c < e then (if t420 t (c + 1) e == 1 then 3 else 1) else 1)
        else (if t420 t (t419 16777216 t c b b) b == 1 then 4 else 1)) else 1;
    if m == 1 then
      let (h, o1) := t415 16777216 t s 2 0 0 0 r o;
      (if h == 0 then 0 else 1, (s, o1))
    else if m == 2 then
      if e == l then (0, (s, o))
      else
        let (h, o1) := t415 16777216 t s 0 0 2 0 (e + 1) (t26 (t280 101 (t26 (t280 113 (t26 (t26 (t6 16777216 t r e o) 9) 2)) 9)) 13);
        (if h == l then 1 else 0, (s, o1))
    else if m == 3 then
      let s1 := t6 16777216 t 0 r s;
      let (h, o1) := t415 16777216 t s1 0 0 2 0 (e + 1) (t26 (t6 16777216 t c e (t26 (t26 (t26 (t280 113 (t26 (t6 16777216 t r c o) 6)) 8) 4) 7)) 9);
      (if h == l then 1 else 0, (s1, o1))
    else
      let a := t419 16777216 t c b b;
      let s1 := t6 16777216 t 0 r s;
      let o1 := t421 16777216 t s1 b (t6 16777216 t a b (t26 (t26 (t6 16777216 t r a o) 4) 17));
      (if bsize o1 == 0 then 0 else 1, (s1, o1))
-- `BldSpec.bare1` from i on, the input's name at [x, y) (y = 0: none yet; 1, 1: the def has none), p the word before
def t423 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, p, i => 0
  | n + 1, t, x, y, p, i =>
    let j := t147 t i;
    let k := bget t j;
    let q := bget t i;
    if j == 0 then 0
    else if q == 14 then
      if y == 0 then
        let c := if k == 8 then bget t (j + 1) else 0;
        let d := if c == 37 then (if bget t (j + 2) == 38 then 1 else 0) else if c == 4 then 2 else 0;
        t423 n t (if d == 1 then i else if d == 2 then 1 else 0) (if d == 1 then j else if d == 2 then 1 else 0) 0 j
      else if (if (if p == 9 then k1 else if p == 33 then 1 else if p == 34 then 1 else if p == 19 then 1 else if p == 13 then 1 else 0) == 1 then
          (if t150 t i j x y == 1 then (if j == bsize t then 1 else if k == 34 then 1 else if k == 18 then 1 else if k == 13 then 1 else if k == 1 then 1 else 0) else 0) else 0) == 1 then 1
      else t423 n t x y 0 j
    else if q == 1 then t423 n t 0 0 0 j
    else t423 n t x y (if j == i + 1 then q else 0) j
-- `BldSpec.go`
def t424 : Nat → Buf → UInt64 → Buf → Buf → Buf
  | 0, t, i, s, o => bnew
  | n + 1, t, i, s, o =>
    if i < bsize t then
      let r := if bget t i == 1 then (if bget t (i + 1) == 14 then t147 t (i + 1) else 0) else i;
      let e := if r == 0 then (if i == 0 then (if bget t i == 1 then 0 else t140 16777216 t i 1 0) else 0) else t140 16777216 t r 1 0;
      if e == 0 then bnew
      else if bget t i == 1 then
        let (k, z) := t422 (t6 16777216 t (i + 1) e bnew) (r - (i + 1)) s (t6 16777216 t i r o);
        let (s1, o1) := z;
        if k == 0 then bnew else t424 n t e s1 o1
      else t424 n t e s (t6 16777216 t i e o)
    else o
-- `BldSpec.bnd` for the names `%k`: the type is one word a, or `List UInt8` for a = 37
def t425 (k a : UInt64) (o : Buf) : Buf :=
  let p := t26 (t26 (t280 k (t26 o 6)) 8) a;
  t26 (if a == 37 then t26 p 38 else p) 7
-- `BldSpec.cat`
def t426 (k a : UInt64) (o : Buf) : Buf :=
  let p := t26 (t26 (t26 (t425 113 4 (t425 105 3 (t425 120 a (t425 110 35 (t280 k (t26 o 1)))))) 8) 37) 38;
  let q := t26 (t280 113 (t26 (t281 0 (t297 p)) 19)) 18;
  let r := t26 (t281 1 (t26 (t280 105 (t26 (t280 120 (t280 110 (t280 k (t26 (t281 1 (t26 (t280 110 q) 10)) 19)))) 6)) 10)) 7;
  t26 (t26 (t280 105 (t280 120 (t26 (t26 (t280 113 (t26 (t26 r 6) 42)) 6) 40))) 7) 7
-- `BldSpec.app`
def t427 (a k b : UInt64) (o : Buf) : Buf :=
  t280 113 (t281 0 (t280 120 (t26 (t280 120 (t26 (t26 (t280 k (t26 (t26 (t26 (t26 (t425 113 4 (t425 120 b (t280 a (t26 o 1)))) 8) 37) 38) 9)) 6) 39)) 7)))
-- 1: the name `%k` occurs from i on
def t428 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, k => 0
  | n + 1, t, i, k =>
    let j := t147 t i;
    if j == 0 then 0 else if t400 t i == k then 1 else t428 n t j k
-- `BldSpec.pre` for the text o, in p
def t433 (o p : Buf) : Buf :=
  let j := t428 16777216 o 0 106;
  let p1 := if t428 16777216 o 0 97 == 1 then t427 97 107 4 (t426 107 4 p) else p;
  let p2 := if (if j == 1 then 1 else t428 16777216 o 0 108) == 1 then t426 108 37 p1 else p1;
  let p3 := if j == 1 then t427 106 108 37 p2 else p2;
  if t428 16777216 o 0 101 == 1 then t26 (t26 (t26 (t26 (t26 (t26 (t280 101 (t26 p3 1)) 8) 37) 38) 9) 30) 31 else p3
def t430 (t : Buf) : Buf :=
  if (if t402 16777216 t 0 (bsize t) == 1 then 1 else t423 16777216 t 0 0 0 0) == 1 then
    let o := t424 16777216 t 0 (t26 (t26 (t26 bnew 0) 0) 0) bnew;
    if (if bsize o < 16776000 then bsize o else 0) == 0 then bnew
    else if t402 16777216 o 0 (bsize o) == 1 then bnew
    else
      let p := if bget o 0 == 1 then 0 else t140 16777216 o 0 1 0;
      if (if p == 0 then bget o 0 else 1) == 1 then t6 16777216 o p (bsize o) (t433 o (t6 16777216 o 0 p bnew)) else bnew
  else t

/-! The elements that are any `UInt8` expression (specification `BldSpec.elms`, in front of `t430`; `BldSpec.dot8`, in front of the types stage; proof ElmSound.lean) -/
-- a word that ends an expression; an operator that binds weaker than `::`; a word behind which an element can start
def t438 (k : UInt64) : UInt64 := if k - 1 < 2 then 1 else if k - 7 < 3 then 1 else if k == 13 then 1 else if k == 18 then 1 else if k == 19 then 1 else if k == 30 then 1 else if k == 33 then 1 else if k == 34 then 1 else if k == 87 then 1 else 0
def t439 (k : UInt64) : UInt64 := if k - 10 < 2 then 1 else if k == 20 then 1 else if k == 22 then 1 else if k == 23 then 1 else if k == 26 then 1 else if k == 27 then 1 else if k == 32 then 1 else 0
def t440 (k : UInt64) : UInt64 := if k == 9 then 1 else if k == 13 then 1 else if k == 19 then 1 else if k == 33 then 1 else if k == 34 then 1 else if k == 87 then 1 else 0
-- `BldSpec.elE` from i on: where the element ends, or 0
def t441 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, d, o => 0
  | n + 1, t, i, d, o =>
    let j := t147 t i;
    let k := bget t i;
    if j == 0 then 0
    else if d == 0 then
      if k == 15 then i else if k == 31 then i else if k == 86 then (if o == 1 then 0 else i)
      else if (if t438 k == 1 then 1 else t2 t i j) == 1 then 0
      else t441 n t j (if k == 6 then 1 else 0) (if t439 k == 1 then 1 else o)
    else t441 n t j (if k == 6 then d + 1 else if k == 7 then d - 1 else d) o
-- `BldSpec.stdE` for [i, e)
def t442 (t : Buf) (i e : UInt64) : UInt64 :=
  let j := t147 t i;
  if j == 0 then 0
  else if bget t i == 6 then (if (if t400 t j == 98 then k1 else if t400 t j == 99 then 1 else 0) == 1 then (if t164 16777216 t j 0 == e then 1 else 0) else 0)
  else if j == e then (if bget t i == 5 then 1 else t404 t i j) else 0
-- `BldSpec.genE`
def t443 (t : Buf) (l i : UInt64) : UInt64 :=
  let e := t441 16777216 t i 0 0;
  if e == 0 then 0 else if e == i then 0 else if (if l == 1 then 86 else bget t e) == 86 then (if t442 t i e == 1 then 0 else 1) else 0
def t444 (c : UInt64) (o : Buf) : Buf := if c == 1 then t26 (t26 (t26 (t26 o 7) 7) 7) 7 else o
-- `BldSpec.elm` from i on: where it stops, and its words behind o
def t445 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, l, c, s, i, o => (i, o)
  | n + 1, t, l, c, s, i, o =>
    let j := t147 t i;
    let k := bget t i;
    if j == 0 then (i, o)
    else if (if k == 7 then 31 else k) == 31 then (i, t444 c o)
    else if (if k == 15 then 86 else k) == 86 then t445 n t l 0 1 j (t26 (t444 c o) k)
    else
      let g := if s == 1 then t443 t l i else 0;
      let b := if c == 1 then 1 else g;
      let o1 := t6 16777216 t i j (if g == 1 then t26 (t280 100 (t26 (t26 (t280 99 (t26 o 6)) 6) 6)) 6 else o);
      if (if k == 30 then 6 else k) == 6 then
        let (r, o2) := t445 n t (if k == 30 then 1 else 0) 0 1 j o1;
        if r < bsize t then t445 n t l b 0 (r + 1) (t26 o2 (bget t r)) else (r, o2)
      else t445 n t l b (t440 k) j o1
def t446 (t : Buf) : Buf :=
  if t402 16777216 t 0 (bsize t) == 1 then
    let (r, o) := t445 16777216 t 0 0 0 0 bnew;
    if r == bsize t then (if bsize o < 16777216 then o else bnew) else bnew
  else t
-- `BldSpec.elms`, then `BldSpec.bld`; a text that has nothing for them is looked at once
def t449 (t : Buf) : Buf :=
  if t402 16777216 t 0 (bsize t) == 1 then t430 (t446 t) else if t423 16777216 t 0 0 0 0 == 1 then t430 t else t
-- the name [i, j) has a dot m words before its end: behind it; else 0
def t447 (t : Buf) (i j m : UInt64) : UInt64 :=
  if (if bget t i == 14 then (if i + m + 1 < j then (if bget t (j - m) == 1 then bget t (j - m + 1) else 0) else 0) else 0) == 46 then (if t437 t (i + 1) (j - m) == 1 then 0 else j - m + 2) else 0
-- `BldSpec.dot8` from i on
def t448 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o =>
    let j := t147 t i;
    let k := t400 t i;
    if j == 0 then o
    else if j == i + 1 then t448 n t j (t26 o (bget t i))
    else if k - 98 < 3 then t448 n t j (t26 o (k + 31))
    else
      let a := t447 t i j 17;
      let b := t447 t i j 19;
      let c := if (if a == 0 then 0 else t284 7 t a 15890615721357172) == 1 then k1 + 16 else if (if b == 0 then 0 else t284 8 t b 3762322555740188532) == 1 then k1 + 18 else 0;
      t448 n t j (if c == 0 then t6 16777216 t i j o else t26 (t26 (t6 16777216 t i (j - c) (t26 (t26 o 6) (if c == 17 then 130 else 131))) 0) 7)

-- the scope frame, the operator forms `t97`, the list stages `t309` and `t449`, then `t128` (`DsSpec.dsM`)
def t50 (t : Buf) : Buf :=
  if bsize t < 16777216 then
    if t19 16777216 t 0 == 1 then t128 (t449 (t309 (t97 (t352 t))))
    else if t19 16777216 t 0 == 2 then t128 (t449 (t309 (t97 (t352 (t16 16777216 t 0 0 bnew 0 bnew)))))
    else bnew
  else bnew

def t51 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then if t0 t i == 0 then 0 else if t4 t i (t0 t i) == 1 then 0 else t51 n t (t0 t i) else 1

def t52 : Nat → UInt64 → Buf → Buf
  | 0, j, o => o
  | n + 1, j, o => if j == 0 then o else t52 n (j - 1) (t26 (t26 o 1) 36)

def t53 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, j, o => bnew
  | n + 1, t, i, p, j, o =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if k == 18 then t53 n t e 1 0 (t26 o 18)
      else if k == 19 then t53 n t e 0 0 (t26 o 19)
      else if p == 1 then
        if t4 t i e == 1 then t53 n t e 1 (j + 1) (t26 (t52 16777216 (j + 2) (t26 o 14)) 0)
        else t53 n t e p j (t6 16777216 t i e o)
      else t53 n t e p j (t6 16777216 t i e o)
    else o

def t54 (t : Buf) : Buf :=
  if t51 16777216 t 0 == 1 then t else
  let o := t53 16777216 t 0 0 0 bnew;
  if bsize o < 16777216 then o else bnew

/-- 1 iff the pattern at `i` (up to its `=>`) holds a `+` (`DsSpec.plusP`) -/
def t158 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0 else if bget t i == 10 then 1 else if bget t i == 19 then 0 else t158 n t (t0 t i)
    else 0

def t55 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => 0
  | n + 1, t, i, a =>
    if i < bsize t then
      if t0 t i == 0 then 0
      else if bget t i == 18 then
        if a == 1 then if t158 16777216 t (t0 t i) == 1 then 0 else t55 n t (t0 t i) 0 else t55 n t (t0 t i) 0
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
          if t158 16777216 t e == 1 then
            let b := t56 16777216 t e;
            if b == 0 then bnew else if b < bsize t then if bget t b == 18 then
              let c := t56 16777216 t (b + 1);
              if c == 0 then bnew
              else t57 n t c 0 (t6 16777216 t e b (t26 (t6 16777216 t (b + 1) c (t26 o 18)) 18))
            else bnew else bnew
          else t57 n t e 0 (t26 o 18)
        else t57 n t e 0 (t26 o 18)
      else if k == 17 then t57 n t e 1 (t26 o 17)
      else t57 n t e a (t6 16777216 t i e o)
    else o

def t58 (t : Buf) : Buf := if t55 16777216 t 0 0 == 1 then t else t57 16777216 t 0 0 bnew

def t80 : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, t, i, p => bnew
  | n + 1, t, i, p =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if t4 t i e == 1 then if p == 1 then t80 n (bset t (i + 2) 35) e 1 else bnew
      else t80 n t e (if k == 1 then 2 else if k == 2 then 1 else if k == 18 then 1 else if k == 9 then 0
        else if k == 19 then 0 else if p == 2 then 1 else p)
    else t

def t92 (t : Buf) : Buf := t80 16777216 (t54 (t58 (t50 t))) 0 0

/-! the ascription stage (`AscSpec.dsA`; proof: AscSound.lean): `t133` finds whether a `let x : UInt64 :=` or `(8 : UInt64)` occurs
(`c` = 64, `@`), or one with `Nat` (`c` = 38, `&`) or `UInt8` (`c` = 56, `@8`; `t393`; none: the tokens pass unchanged, no allocation); `t135` copies the tokens after the defs
of `@`, `&` and `@8` (`t136`), without the type, with `@ (` after the `:=` and `)` before the `;` of an ascribed let, `@` (`t134`) before an ascribed number.  `s` is the stack of open lets
as bits above a leading 1 (lowest bit: the innermost let, 1 = ascribed); more than 61 open lets are rejected. -/

-- after a token at e that starts with x: `: UInt64` and z: 64; `: Nat` and z: 38; `: UInt8` and z: 56; else 0 (`ascHead`)
def t132 (t : Buf) (e x z : UInt64) : UInt64 :=
  let j := t0 t e;
  if bget t e == x then if j == 0 then 0 else if bget t j == 8 then if bget t (j + 2) == z then
    if bget t (j + 1) == 3 then 64 else if bget t (j + 1) == 38 then 56 else if bget t (j + 1) == 35 then 38 else 0 else 0 else 0 else 0

-- the ascription after the token at i, which ends at e (`asc1`)
def t393 (t : Buf) (i e : UInt64) : UInt64 := if bget t i == 2 then t132 t e 14 9 else if bget t i == 6 then t132 t e 5 7 else 0

def t133 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, c => 0
  | n + 1, t, i, c =>
    if i < bsize t then
      let e := t0 t i;
      if e == 0 then 0 else if t393 t i e == c then 2 else t133 n t e c
    else 1

-- the identity's name for c
def t134 (o : Buf) (c : UInt64) : Buf := t26 (t26 (t26 (if c == 56 then t26 (t26 (t26 o 14) 1) 64 else t26 o 14) 1) c) 0

def t135 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, s, o => bnew
  | n + 1, t, i, s, o =>
    if i < bsize t then
      let e := t0 t i;
      let g := t0 t e;
      let c := t393 t i e;
      if e == 0 then bnew
      else if bget t i == 2 then
        if s < 4611686018427387904 then
          if c == 0 then t135 n t e (s + s) (t26 o 2)
          else t135 n t (g + 3) (s + s + 1) (t26 (t134 (t26 (t6 16777216 t e g (t26 o 2)) 9) c) 6)
        else bnew
      else if bget t i == 13 then
        if s == 1 then t135 n t e 1 (t26 o 13)
        else if s &&& 1 == 1 then t135 n t e (s >>> 1) (t26 (t26 o 7) 13)
        else t135 n t e (s >>> 1) (t26 o 13)
      else if c == 0 then t135 n t e s (t6 16777216 t i e o)
      else t135 n t (g + 3) s (t26 (t6 16777216 t e g (t134 (t26 o 6) c)) 7)
    else o

-- the identity def with the name c and the type k, but nothing if a is 1
def t136 (o : Buf) (a c k : UInt64) : Buf := if a == 1 then o else t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t26 (t134 (t26 o 1) c) 6) 14) 1) 97) 0) 8) k) 7) 8) k) 9) 14) 1) 97) 0

/-- the ascription stage -/
def t137 (t : Buf) : Buf :=
  let a := t133 16777216 t 0 64;
  let b := t133 16777216 t 0 38;
  let d := t133 16777216 t 0 56;
  if a * b * d == 0 then bnew
  else if a * b * d == 1 then t
  else
    let g := t390 16777216 t t366 0 0;
    let o := t135 16777216 t (if g == 1 then k1 + 49 else 0) 1 (t136 (t136 (t136 (if g == 1 then t366 else bnew) a 64 3) b 38 35) d 56 38);
    if bsize o < 16777216 then o else bnew

/-! the propositional spellings (`PropSpec.props`; proof: PropSound.lean), written in place: `d` the paren depth, `m` the family of connectives seen in
the condition (1: `&&` `||`, 2: `∧` `∨`), `t139` a token's family -/
def t139 (k : UInt64) : UInt64 := if k == 64 then 1 else if k == 65 then 1 else if k == 80 then 2 else if k == 81 then 2 else 0

-- outside parentheses a new condition may start after k
def t345 (k : UInt64) : UInt64 :=
  if k == 9 then 1 else if k == 13 then 1 else if k == 18 then 1 else if k == 19 then 1 else if k == 33 then 1 else if k == 34 then 1 else 0
def t138 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf
  | 0, t, i, d, m => bnew
  | n + 1, t, i, d, m =>
    if i < bsize t then
      let e := t0 t i;
      let k := bget t i;
      if e == 0 then bnew
      else if k == 6 then t138 n t e (d + 1) m
      else if k == 7 then t138 n t e (if d == 0 then 0 else d - 1) m
      else if k == 1 then t138 n t e 0 0
      else if k == 32 then t138 n t e d (if d == 0 then 0 else m)
      else if k < 64 then t138 n t e d (if (if d == 0 then t345 k else 0) == 1 then 0 else m)
      else if 85 < k then t138 n t e d m
      else if t139 k + m == 3 then bnew
      else if 83 < k then bnew
      else t138 n t e d (if t139 k == 0 then m else t139 k)
    else t

end C
