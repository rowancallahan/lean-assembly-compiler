/- Nano/Lexer/Sml5: the code of the small forms as a whole (specification: `SmlSpec.go`, `SmlSpec.sml`).  An empty result: rejected. -/
import Nano.Lexer.Sml2
import Nano.Lexer.Sml3
import Nano.Lexer.Sml4
set_option linter.unusedVariables false
namespace C

-- the size of a buffer, 0: too long
def t539 (t : Buf) : UInt64 := if bsize t < 16777216 then bsize t else 0
-- a declaration: `min` and `max`, then the lets
def t540 (d o : Buf) : Buf := if t539 d == 0 then bnew else t519 16777216 d 0 (bpush (bpush (bpush bnew 0) (bsize d)) 0) 0 o
def t541 (d o : Buf) : Buf :=
  if t539 d == 0 then bnew
  else t540 (t524 16777216 d 0 0 (bpush (bpush (bpush (bpush (bpush bnew 0) (bsize d)) 0) 0) 0) 0 bnew) o
-- `SmlSpec.go` from i on
def t542 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, o => bnew
  | n + 1, t, e, i, o =>
    if i < e then
      let j := t0 t i;
      let u := t531 16777216 t e j;
      let o1 := t541 (if bget t i == 1 then t512 t u j bnew else t6 16777216 t j u bnew) (t6 16777216 t i j o);
      if bsize o1 == 0 then bnew else t542 n t e u o1
    else o
def t543 (t : Buf) : Buf := if t539 t == 0 then bnew else t542 16777216 t (bsize t) 0 bnew
def t544 (t : Buf) : Buf := if t539 t == 0 then bnew else t543 (t537 t)
-- **the small forms** (`SmlSpec.sml`)
def t545 (t : Buf) : Buf :=
  let o := t544 (t500 16777216 t (bsize t) 0 0 bnew);
  if t539 o == 0 then bnew else o
end C
