# What the owner should review (state: 2026-12-27, the batch after green b05e1272)

`Spec/` and the headline theorem did not change in this wave. What did change are the files below: rules the proofs
*follow* but do not *check against Lean*. If a rule here differs from Lean, every proof still passes and nano gives a
different meaning. That happened once (first row). Compare against base 52b8f82f with
`git diff 52b8f82f HEAD -- <file>`, on this commit.

## 1. Rule files that changed, most important first

| File | Size | What it decides | What to look for |
|---|---|---|---|
| `Nano/Lexer/DsSpec.lean` | 605 lines, was 184 | rewrites nicer syntax into simple syntax, in 7 fixed stages | Does a rewrite join two things Lean types separately? The two-value `match` did (`match 5 - 7, b with`, fixed). Read `armCode2`, `cmpDs`, the or-pattern code, `dsS`, `dsW`, `holes`. |
| `Nano/Lexer/PipeSpec.lean` | 133, new | `<|`, `$`, `|>` | precedence; what is rejected on purpose (listed in its header) |
| `Nano/Lexer/NlSpec.lean`, `LaySpec.lean` | 53 new, 302 (was 228) | where a `let` without `;` ends | rule NL: line and column cases |
| `Nano/Lexer/KwRes.lean` | 185, new, generated | the 167 words that can't be names | a missing word lets nano accept what Lean rejects |
| `Nano/Lexer/Lex2Spec.lean` | 258, was 235 | the symbol table | `tags_distinct` proves no two symbols clash |
| `Nano/Parser/ParSpec.lean` | a few lines | a shift amount can be any expression | binds as in Lean |
| `Nano/Parser/NumSpec.lean` | 438, was 257 | when a plain number is a `UInt64` | rewritten and stricter. Lean decides a number's type late (default `Nat`); nano must reject where it would guess wrong. The most likely file to hide a wrong meaning. |
| `Nano/Lexer/FunSpec.lean` | 156, new | `def f : T → U := fun x => …` and definitions by cases become plain definitions | are names and types paired in the right order; which names a pattern may bind |
| `Nano/Lexer/NameSpec.lean`, `NameData.lean` | 45 new; 2,108 new, generated | names Lean already uses can't be defined | read the 45 lines; the data is a list made by Lean |
| `Nano/SelfHost/Bridge/SemX.lean` (`svF`, `stF`, `rightF`), `Nano/Run/NdSem.lean` (`leafR`) and `sv`, `st`, `rightS` | about 10 lines | how much memory a program is said to need | old and new side by side in `CODE_LIMIT.md`; `AuditSpace.spaceC_ex1_eq` went from 16777328 to 16777320 bytes |
| `Nano/Expr/ExprSpec.lean` | 8 lines | `emitXs` reads text with the new `let` rule | uses `lexN` |

What stands behind these rules today: tests only. The `terms` step compares nano's term with Lean's own for 12,560
functions (0 different), and fuzzing compares outputs. Programs of a shape nobody generated are not covered.

## 2. Known gaps
One known program shape that nano accepts and Lean rejects (found 2026-12-27; also on green b05e1272):
`let (k1, k2) := (match a with | 0 => (0, 0) | _ => (1, 1)); k1`. Lean makes `k1` a `Nat`, nano a `UInt64`. No wrong value
is known from it. Fix: branch `keep_round1_numfix`. The 12 older cases about plain numbers are now tests that must be rejected (`Testing/nano/v2self/fuzz/feat_hand/strict_fixed.txt`).
**The compiler accepts some programs that the headline does not cover** (found 2026-12-27). The headline assumes
`emitXs src = .ok o`; the comments in `Main/Joint.lean` call that "the compiler accepts the source", which is not the same.
For a tuple with a plain number, such as `let k := (b, 1); 3`, the compiler gives code but `emitXs` gives no term. The
theorem stays true but says nothing about that program. Tests found no wrong value. The new number rule
(`keep_round1_numfix`) should reject these; a theorem "accepted, so covered" is planned. The comments are yours to change.
**Closed on branch `keep_round1_accept`**: the theorem is proved (`ExprSpec.emitXs_of_accept`). `ACCEPT.md` has it, two small changes to rule files
with their old and new lines, and a proposal for the wording of the headline.
The other direction: nano rejects some valid programs that mix plain numbers with shifts or matches
(`Testing/notes/STRICT_GAPS.md`).

## 3. Coming next, not on green yet
- `keep_round1_structnative`: structures. New trusted file `Nano/Lexer/TypSpec.lean` (435 lines) and about 90 lines for
  the new syntax. A structure is read as nested pairs of its fields (decision 1 below).
- `keep_round1_feunary`: `-a`, `~~~a`, named operators such as `UInt64.add a b`, `max`, `min`.
- `keep_round1_codesize2`: smaller code. `memoryNeeded`, `svF` and `stF` are to stay as they are.
- `keep_round1_trialexport`: an optional tool that proves, per program, that nano's text computes the user's own Lean
  function. Its statements `CodeComputes` and `RightOrStops` need a review before anyone relies on them.

## 4. Decisions waiting for the owner
1. **Structures as pairs.** May nano's theorem describe a structure program by its version with pairs? The program's
   input and output stay the same; that the swap keeps the meaning is tested, not proved (`STRUCT_NATIVE.md`).
2. **Output space.** An output longer than the caller's block is written past its end, with a success status. Either
   callers must always give 2 MiB (then `nano_outcome_full` applies), or nano gets the length and stops
   (`Spec/` change; recommended for later). `Testing/notes/CLEAN_STOP.md` section 5.
3. **The x86 output limit of 2 MiB** is a number in the clean-stop theorems. `Testing/notes/CODE_LIMIT.md`.
4. **8-bit jumps on x86** would make x86 code about 22% smaller, but change the decoder in the proposed x86 Spec file.
5. **The x86 Spec file** (`Testing/x86/Spec/X86/Kraken.lean`) is still a proposal.
6. **Numbers over 64 bits:** the temporary rule and what closes it: `Testing/notes/MUST_FIX_NAT_64BIT.md`.
