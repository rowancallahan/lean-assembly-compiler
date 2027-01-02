/- Nano/Lexer/Sml3: the code of the small forms, part 3 (specification: `SmlSpec.mm`): `min k (E)` is `(let %h := E; min k %h)`, the same for `max` and for the first operand (`%g`).
Testing/notes/ARRAYS.md, step 1.  An empty result: rejected.  An operand can have such a `min` in it, too: a stack as in `t519`, its entries have five words: the place of the entry below,
the end of the operand that is being read, the places of `min`, of the second operand, and behind the second operand. -/
import Nano.Lexer.Sml
set_option linter.unusedVariables false
namespace C

-- `SmlSpec.opnd` at i: the place behind the operand, 0: none
def t520 (t : Buf) (r i : UInt64) : UInt64 :=
  let k := if i < r then bget t i else 0;
  if k == 6 then
    let q := t501 16777216 t r 8 15 (i + 1) 0;
    if (if q == i + 1 then 0 else if q < r then bget t q else 0) == 7 then
      if (if q + 1 < r then bget t (q + 1) else 0) == 55 then 0 else q + 1
    else 0
  else if (if k == 14 then k1 else if k == 5 then 1 else 0) == 1 then t0 t i else 0
-- `SmlSpec.argPos`, p: the first word of the token in front (0: none)
def t521 (p : UInt64) : UInt64 :=
  if p == 7 then 1 else if p == 31 then 1 else if p == 14 then 1 else if p == 5 then 1 else if p < 39 then 0 else if p < 48 then 1 else 0
-- `min x y )` for the `min` at i, its second operand at u
def t522 (t : Buf) (i u : UInt64) (o : Buf) : Buf :=
  let j := t0 t i;
  let q := t6 16777216 t i j o;
  let q := if bget t j == 6 then t280 103 q else t6 16777216 t j u q;
  t26 (if bget t u == 6 then t280 104 q else t6 16777216 t u (t0 t u) q) 7
-- `let n :=` for an operand: n is `%g` (k = 103) or `%h` (104)
def t523 (k : UInt64) (o : Buf) : Buf := t26 (t280 k (t26 o 2)) 9
-- `SmlSpec.mm` from i on, p: the first word of the token in front, k: the top entry of s
def t524 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, p, s, k, o => bnew
  | n + 1, t, i, p, s, k, o =>
    let r := bget s (k + 1);
    if i < r then
      let j := t0 t i;
      let m := if t521 p == 1 then 0 else t100 t i j;
      let u := if (if m == 186488 then k1 else if m == 186990 then 1 else 0) == 1 then t520 t r j else 0;
      let e := if u == 0 then 0 else t520 t r u;
      if (if e == 0 then 0 else if bget t j == 6 then k1 else if bget t u == 6 then 1 else 0) == 1 then
        let f := if bget t j == 6 then k1 else 0;
        t524 n t (if f == 1 then j + 1 else u + 1) 9 (t26 (t26 (t26 (t26 (t26 s k) (if f == 1 then u - 1 else e - 1)) i) u) e) (bsize s) (t523 (if f == 1 then 103 else 104) (t26 o 6))
      else t524 n t j (bget t i) s k (t6 16777216 t i j o)
    else if k == 0 then o
    else
      let a := bget s (k + 2);
      let u := bget s (k + 3);
      let e := bget s (k + 4);
      if (if i < u then bget t u else 0) == 6 then
        t524 n t (u + 1) 9 (t26 (t26 (t26 (t26 (t26 s (bget s k)) (e - 1)) a) u) e) (bsize s) (t523 104 (t26 o 13))
      else t524 n t e 7 s (bget s k) (t522 t a u (t26 o 13))
end C
