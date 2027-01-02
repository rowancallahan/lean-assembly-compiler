/- Nano/Lexer/Byt: `Bytes`, the last rewriting step (specification: `BytSpec.byts`).  Testing/notes/READ_BUILT.md. -/
import Nano.Lexer.Dsm
set_option linter.unusedVariables false
namespace C

-- 1: `Bytes` occurs from i on
def i1 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if i < bsize t then (if bget t i == 4 then 1 else i1 n t (t0 t i)) else 0
-- 1: from i on, `Bytes` comes before `List`, `:=` and `|`
def i2 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      let c := bget t i;
      if c == 4 then 1 else if c == 37 then 0 else if c == 9 then 0 else if c == 18 then 0 else i2 n t (t0 t i)
    else 0
-- 1: the name at i is `m`
def i3 (t : Buf) (i : UInt64) : UInt64 :=
  if bget t i == 14 then (if bget t (i + 1) == 1 then (if bget t (i + 2) == 109 then (if bget t (i + 3) == 0 then 1 else 0) else 0) else 0) else 0
def i4 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o =>
    if i < bsize t then
      let c := bget t i;
      let e := t0 t i;
      i4 n t e (if c == 1 then t26 o (if i2 16777216 t e == 1 then (if i3 t e == 1 then 1 else 21) else 1) else if c == 4 then t26 (t26 o 37) 38 else t6 16777216 t i e o)
    else o
def i0 (t : Buf) : Buf :=
  if i1 16777216 t 0 == 0 then t
  else
    let o := i4 16777216 t 0 bnew;
    if bsize o < 16777216 then o else bnew

end C
