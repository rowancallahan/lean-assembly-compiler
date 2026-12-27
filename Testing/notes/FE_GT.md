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
* Speed and size (RISC-V, a loop of 100,000 rounds with the test in it; the whole loop is counted):

| test | instructions per round, before | now | bytes of code less |
|---|--:|--:|--:|
| `a > s`, `a > 7` | 73 | 41 | 132 |
| `a <= s` | 78 | 46 | 132 |
| `a > s && a <= 900` | 119 | 55 | 264 |
| `a < s`, `a >= s` | 37, 50 | 37, 50 | 0 |

So 32 instructions less per `>` or `<=`: the constant 2^64 - 1 was built twice, and two xors went through the stack. `NAT_PLAN.md` said "two instructions"; that was wrong.

* The compiler compiling itself: 1,731,279,945 -> 1,722,768,130 instructions (-0.5 %), 594,124 -> 590,616 bytes. Its source has no `>`, so this is only the smaller source.

## Next

`Nat` can use the same code: `b < a` holds for both types.
