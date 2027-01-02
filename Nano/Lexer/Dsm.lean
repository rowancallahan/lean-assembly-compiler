/- Nano/Lexer/Dsm: the stages of the desugaring one after the other (`t50`, `t92`), and the small ones around them: step clauses, holes, ascriptions, the propositional spellings.
Specification: Nano/Lexer/DsSpec.lean.  The stages themselves: Dsg.lean, the small forms: Sml.lean. -/
import Nano.Lexer.Sml
set_option linter.unusedVariables false
namespace C

-- the scope frame, the small forms `t545`, the operator forms `t97`, the list stages `t309`, `t446` and `t430`, then `t128` (`DsSpec.dsM`)
def t50 (t : Buf) : Buf :=
  if bsize t < 16777216 then
    if t19 16777216 t 0 == 1 then t128 (t430 (t446 (t309 (t97 (t352 (t545 t))))))
    else if t19 16777216 t 0 == 2 then t128 (t430 (t446 (t309 (t97 (t352 (t545 (t16 16777216 t 0 0 bnew 0 bnew)))))))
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
(`c` = 64, `@`), or one with `Nat` (`c` = 38, `&`) `UInt8` (`c` = 56, `@8`) or `UInt32` (`c` = 50, `@32`; `t393`; none: the tokens pass unchanged, no allocation); `t135` copies the tokens after the defs
of `@`, `&`, `@8` and `@32` (`t136`), without the type, with `@ (` after the `:=` and `)` before the `;` of an ascribed let, `@` (`t134`) before an ascribed number.  `s` is the stack of open lets
as bits above a leading 1 (lowest bit: the innermost let, 1 = ascribed); more than 61 open lets are rejected. -/

-- after a token at e that starts with x: `: UInt64` and z: 64; `: Nat` and z: 38; `: UInt8` and z: 56; `: UInt32` and z: 50; else 0 (`ascHead`)
def t132 (t : Buf) (e x z : UInt64) : UInt64 :=
  let j := t0 t e;
  if bget t e == x then if j == 0 then 0 else if bget t j == 8 then if bget t (j + 2) == z then
    if bget t (j + 1) == 3 then 64 else if bget t (j + 1) == 38 then 56 else if bget t (j + 1) == 135 then 50 else if bget t (j + 1) == 35 then 38 else 0 else 0 else 0 else 0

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
def t134 (o : Buf) (c : UInt64) : Buf := t26 (t26 (t26 (if c == 56 then t26 (t26 (t26 o 14) 1) 64 else if c == 50 then t26 (t26 (t26 (t26 (t26 o 14) 1) 64) 1) 51 else t26 o 14) 1) c) 0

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
  let w := t133 16777216 t 0 50;
  if a * b * d * w == 0 then bnew
  else if a * b * d * w == 1 then t
  else
    let g := t390 16777216 t t366 0 0;
    let o := t135 16777216 t (if g == 1 then k1 + 49 else 0) 1 (t136 (t136 (t136 (t136 (if g == 1 then t366 else bnew) a 64 3) b 38 35) d 56 38) w 50 135);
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
