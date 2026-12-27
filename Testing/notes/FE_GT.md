# `>` with a comparison code of its own

Branch `keep_round1_gt`, on `keep_round1_counter`. Step 1 of `NAT_PLAN.md`.

**Before:** `a > b` was rewritten to `(a ^^^ M) < (b ^^^ M)`, M = 2^64 - 1. **Now:** the parser reads `>` and gives it code 4; the machine test is `<` with the two registers exchanged. `<=` is the negation of `>`, as before.
The operands stay in the order of the source, which the number rule needs.

## Trusted definitions that change

| file | definitions | change |
|---|---|---|
| `Nano/Base/CmpTab.lean` | `row`, `CmpOk` | one row: code 4, `b < a`, branch `bltu` with the operands exchanged. `Sem` reads the table; its own text is the same |
| `Nano/Lexer/DsSpec.lean` | `cmpCore`, `isNew`, `cls`, `scan`, `kOf`, `cgo` | `>` is an ordinary comparison token. `XM`, `cmpSw`, one class and two stack cells are gone |
| `Nano/Parser/ParSpec.lean` | `okTag`, `pExpr` | token 60 (`>`) after `if A` |
| `Nano/Expr/ExprSpec.lean` | `iteX` (the old one is `iteC`) | code 4 is written `b < a`, which is what Lean's `a > b` unfolds to |

`Spec/` and the statements of the main theorems: unchanged.

## What a user gains

* Programs that were refused only because of the xor: after `let k := 3`, now also `k > 2`, `2 <= k`, `3 > 2`. Of the fixed test programs 49 more are accepted, none fewer.
* Speed and size: MEASURE

## Next

`Nat` can use the same code: `b < a` holds for both types.
