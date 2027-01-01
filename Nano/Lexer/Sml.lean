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
end C
