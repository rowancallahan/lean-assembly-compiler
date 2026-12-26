# What the owner should review (state: green c20cb515, 2026-12-26)

`Spec/` and the headline theorem did not change in this wave. What did change are the files below: rules the proofs
*follow* but do not *check against Lean*. If a rule here differs from Lean, every proof still passes and nano gives a
different meaning. That happened once (first row). Compare against base 52b8f82f with
`git diff 52b8f82f c20cb515 -- <file>`.

## 1. Rule files that changed, most important first

| File | Size | What it decides | What to look for |
|---|---|---|---|
| `Nano/Lexer/DsSpec.lean` | 598 lines, was 184 | rewrites nicer syntax into simple syntax, in 7 fixed stages | Does a rewrite join two things Lean types separately? The two-value `match` did (`match 5 - 7, b with`, fixed). Read `armCode2`, `cmpDs`, the or-pattern code, `dsS`, `dsW`, `holes`. |
| `Nano/Lexer/PipeSpec.lean` | 133, new | `<|`, `$`, `|>` | precedence; what is rejected on purpose (listed in its header) |
| `Nano/Lexer/NlSpec.lean`, `LaySpec.lean` | 53 new, 302 (was 228) | where a `let` without `;` ends | rule NL: line and column cases |
| `Nano/Lexer/KwRes.lean` | 185, new, generated | the 167 words that can't be names | a missing word lets nano accept what Lean rejects |
| `Nano/Lexer/Lex2Spec.lean` | 256, was 235 | the symbol table | `tags_distinct` proves no two symbols clash |
| `Nano/Parser/ParSpec.lean` | a few lines | a shift amount can be any expression | binds as in Lean |
| `Nano/Parser/NumSpec.lean` | 2 rules | when a plain number is a `UInt64` | weakest file: known gaps, a new version is coming |
| `Nano/Expr/ExprSpec.lean` | 8 lines | `emitXs` reads text with the new `let` rule | uses `lexN` |

What stands behind these rules today: tests only. The `terms` step compares nano's term with Lean's own for 12,560
functions (0 different), and fuzzing compares outputs. Programs of a shape nobody generated are not covered.

## 2. Known gap on green
nano accepts some programs Lean rejects, all about plain numbers, e.g. `match 7 with | 255 => a | p => p`
(`Testing/nano/v2self/fuzz/feat_hand/base_gaps.txt`). No wrong value is known. Fix: branch `keep_round1_strictgaps`.
Also: constructor names as pattern variables (`match a with | none => 1`) and the same name twice in a pair pattern
(`let (x, x) := …`). Fix: branch `keep_round1_fefun`.

## 3. Coming next, not on green yet
- `keep_round1_strictgaps`: new number rule (`NumSpec`) and Lean's own names as forbidden names (`NameSpec`). Stricter
  only. It also rejects some valid programs.
- `keep_round1_codelimit`: smaller code. `memoryNeeded` keeps its text, but definitions under it change (`svF`, `stF`,
  `sv`, `st`; `Testing/notes/CODE_LIMIT.md` has old and new side by side).

## 4. Decisions waiting for the owner
1. **Output space.** An output longer than the caller's block is written past its end, with a success status. Either
   callers must always give 2 MiB (then `nano_outcome_full` applies), or nano gets the length and stops
   (`Spec/` change; recommended for later). `Testing/notes/CLEAN_STOP.md` section 5.
2. **The x86 output limit of 2 MiB** is a number in the clean-stop theorems. `Testing/notes/CODE_LIMIT.md`.
3. **8-bit jumps on x86** would make x86 code about 22% smaller, but change the decoder in the proposed x86 Spec file.
4. **The x86 Spec file** (`Testing/x86/Spec/X86/Kraken.lean`) is still a proposal.
5. **Numbers over 64 bits:** the temporary rule and what closes it: `Testing/notes/MUST_FIX_NAT_64BIT.md`.
