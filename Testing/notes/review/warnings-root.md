# Build warnings: root package + bridge (review area `warnings-root`)

Tree: keep_round1_integ2 @ 46e2b4b7. Lean 4.35.0-rc3, 4 cores / 15 GB container. Read-only review: no .lean, script
or doc changed. Raw list (one line per distinct warning, `file:line:col: [kind] [seen in] message`):
`Testing/notes/review/warnings-root.txt`.

## What was built, and what was not

| build | command | result | wall |
|---|---|---|--:|
| bridge | `cd bridge && lake build` (cold, incl. con-leche) | exit 0, 811 jobs | 1487 s |
| root | `lake build` (cold, incl. Sail RV model) | **NOT FINISHED at the timebox**: 298 of 742 jobs after 1630 s | > 1630 s |

Both ran at the same time on the 4 cores, so neither wall time is a clean number. The notes give 1884–2024 s for a
cold root build alone (SCALAR_FREE.md); this run was on course to be slower than that (estimate, because of sharing).

Root coverage at the snapshot: 76 Sail/LeanRV64D modules + 222 own modules. Own modules built per folder (built / files
in folder): Spec 9/12, Nano/Base 17/34, Codegen 7/11, Lexer 13/15, Lib 2/2, Main 7/22, Ownership 5/12, Parser 29/104,
Run 19/131, SelfHost 114/212, Tests 1/10. **So the root counts below are a lower bound.** The big gaps are Nano/Run
(112 files unseen), Nano/Parser (75), Nano/SelfHost (98, mostly generated SrcLink/Cert), Nano/Base/Riscv.
The bridge build compiles 44 Nano modules itself, so some Nano files are covered by the bridge log even where root
had not reached them. Nano/Expr is not a root default target; it is seen only through the bridge.

No errors in either log. No warning came from the Sail model, Sail library or con-leche.
Setup used: toolchain tarball from the lean4 GitHub release; `../deps/sail-riscv-lean-435` = worktree of
`origin/keep_round1_deps-rv-regen435` @ dc3e7a5 (as the notes describe). Nothing was blocked.

## Totals (distinct file:line:col, duplicates between the two builds merged)

5013 warnings + 17 `#print axioms` info lines. 3245 seen only in root, 658 only in bridge, 1127 in both.

| kind | count | share |
|---|--:|--:|
| `linter.unusedSimpArgs` (simp argument unused) | 2308 | 46% |
| deprecated name | 2117 | 42% |
| `linter.unusedVariables` | 543 | 11% |
| `linter.unusedSectionVars` | 44 | 1% |
| `linter.unnecessarySimpa` | 1 | |

Deprecated names, raw log lines (not de-duplicated, 2713): `if_neg`→`ite_eq_right` 1075, `if_pos`→`ite_eq_left` 760,
`if_true`→`ite_true` 440, `if_false`→`ite_false` 435, `List.take_succ`→`List.take_add_one` 2,
`dif_pos`→`dite_eq_left` 1. Six names in total.

### Per folder

| folder | total | unusedSimpArgs | deprecated | unusedVariables | other |
|---|--:|--:|--:|--:|--:|
| Nano/Run | 1741 | 1689 | 34 | 18 | |
| Nano/Lexer | 1171 | 268 | 805 | 98 | |
| Nano/Codegen | 576 | 12 | 490 | 74 | |
| Nano/Ownership | 528 | 84 | 358 | 84 | 1 sectionVars, 1 info |
| bridge/Bridge | 451 | 203 | 176 | 16 | 43 sectionVars, 13 info |
| Nano/Parser | 365 | 14 | 114 | 235 | 1 simpa, 1 info |
| Nano/SelfHost | 123 | 7 | 113 | 3 | |
| Nano/Expr (bridge only) | 42 | 31 | 11 | | |
| Nano/Lib | 14 | | | 14 | |
| Nano/Base | 9 | | 8 | 1 | |
| Nano/Main | 9 | | 7 | | 2 info |
| Nano/Tests | 1 | | 1 | | |
| Spec | 0 | | | | |

### Top 20 files

| # | file | warnings | mostly |
|--:|---|--:|---|
| 1 | Nano/Run/SafeRun.lean | 1646 | unusedSimpArgs (1637) |
| 2 | Nano/Codegen/GenRef.lean | 502 | deprecated (490) |
| 3 | Nano/Lexer/DsSound.lean | 474 | deprecated 358, simp args 113 |
| 4 | Nano/Lexer/Lex2Sound.lean | 385 | deprecated 251, simp args 134 |
| 5 | Nano/Ownership/OwnPLoops.lean | 258 | deprecated 197, simp args 60 |
| 6 | Nano/Parser/NumC.lean | 120 | unusedVariables (nano source) |
| 7 | Nano/Lexer/LaySound1.lean | 111 | deprecated 107 |
| 8 | Nano/Parser/Par1.lean | 98 | unusedVariables (nano source) |
| 9 | Nano/Ownership/Own.lean | 77 | unusedVariables (nano source) |
| 10 | Nano/SelfHost/SrcLink/SrcLink.lean | 77 | deprecated 70 |
| 11 | bridge/Bridge/GenIte.lean | 71 | simp args 46 |
| 12 | Nano/Ownership/OwnPNode.lean | 64 | |
| 13 | Nano/Ownership/OwnPFrame.lean | 61 | |
| 14 | Nano/Lexer/DsTok.lean | 55 | |
| 15 | bridge/Bridge/Close/LoopNoCEmit.lean | 49 | simp args 39 |
| 16 | Nano/Lexer/Lex2.lean | 43 | unusedVariables (nano source) |
| 17 | Nano/Expr/Correct.lean | 42 | |
| 18 | Nano/Lexer/Dsg.lean | 41 | unusedVariables (nano source) |
| 19 | Nano/Parser/ParRunFlat.lean | 41 | |
| 20 | Nano/Lexer/LaySound2.lean | 41 | |

The top 5 files hold 3265 of 5013 (65%). SafeRun.lean alone is a third: 882 lines, up to 25 unused simp arguments
on a single line (repeated `upd_other _ _ (show … ≠ … by decide)` lists).

## Fix per kind

### Safe mechanical (proof-only files; no statement, no generated input changes)

1. **Deprecated names (2117).** Textual rename in proof files: `if_true`→`ite_true`, `if_false`→`ite_false`,
   `List.take_succ`→`List.take_add_one`. Lean prints an `[apply]` replacement for every site.
   Rebuild after: a rename can change what `simp`/`rw` does only if the new lemma is stated differently.
   `if_pos`→`ite_eq_left`, `if_neg`→`ite_eq_right`, `dif_pos`→`dite_eq_left` (1836 raw lines) are the bulk; I did not
   check that the replacements have the same statement/argument shape as the old names in this toolchain, so treat
   those three as "rename, then build" rather than blind sed. If a rename breaks a `rw [if_pos h]`, the cheap
   alternative is `simp only [h, ↓reduceIte]` or a file-level `set_option linter.deprecated false` (2 files in bridge
   already do this with `in`).
2. **unusedSimpArgs in proof files (≈2300).** Delete the named argument; Lean prints the reduced `simp [...]` call
   for each site. Safe by construction (the argument was not used), but with many per line apply them one line at a
   time from the `[apply]` text, not by hand. For SafeRun.lean (1637) the cheaper choice is one file-level
   `set_option linter.unusedSimpArgs false`: the lists are uniform "all register inequalities" tables and pruning
   them per call makes the proofs brittle to model changes. 31 files in the tree already set this option.
3. **unnecessarySimpa (1).** Nano/Parser/ParTreeOK.lean:158: `simpa` → `simp`.
4. **unusedVariables in proof files (69 of 543).** ParSpecTail 8, OwnPBase 6, CallExact 5, ParRunWFStep 5, bridge 16,
   others: prefix with `_` or drop the binder. Check each is a local `have`/`fun`/pattern binder and not a theorem
   argument (dropping an argument changes the statement and its callers).
5. **`#print axioms` info lines (17 seen; 108 `#print axioms` in the sources, 76 of them in Arm/apc).** These are
   deliberate checks; they are info, not warnings. Leave, or move to the review scripts if a quiet log is wanted.

### Needs a look

1. **unusedVariables in nano source files: 474 of 543.** NumC 120, Par1 98, Own 77, Lex2 43, Dsg 41, JArm 30,
   Gen 22, GenArm 19, Lib/Math 14, Lay 8, JArmTop 2. These files are the compiler's own source in the nano subset.
   Chain, Lex2, Lay, Dsg, Par1, NumC, Own, Gen are inputs of `Testing/scripts/generated.py` group `self-s`
   (self_S.lean, self_S_input.txt), which feeds the generated Cert/, SrcLink/, CData, CLean files and the fixpoint.
   Renaming `x` to `_x` or dropping a binder changes the source text, so every generated group must be regenerated
   and the self-host gate rerun. Some look deliberate, e.g. NumC.lean:25 `let z := bsize b + … ;` with `z` unused
   (touching every buffer). Also unknown to me: whether the nano lexer accepts `_x` names.
   Lowest-risk option: do not touch the source; silence in the build instead. `build_self_S.py` drops only
   `import`/`namespace`/`end C` lines, so an in-file `set_option` line would leak into self_S.lean; a lakefile
   `leanOptions`/`weak.linter.unusedVariables = false` is not per-file. This needs an owner decision; no mechanical
   fix is safe here.
2. **unusedSectionVars (44; 43 in bridge: GenIte 8, GenBits 7, LoopNoCEmit 7, …).** A `variable` is included in a
   theorem that does not use it. The fix (`omit … in`, or narrowing the `variable`) changes the theorem's signature,
   so callers that pass the argument explicitly break. Per-theorem check needed.
3. **Generated files.** Nano/SelfHost/SrcLink/SrcLink.lean has 77 (70 deprecated). SrcLink.lean itself is not in the
   generated outputs list (Data*/Chk*/Chain/Top are), but confirm before editing. Any warning in a generated output
   must be fixed in its generator, not in the file. Nano/SelfHost/Cert/OutSpec.lean (3) same question.
4. **Unbuilt two thirds of root.** The numbers for Nano/Run, Nano/Parser, Nano/Base/Riscv, Nano/Main, Nano/Tests
   are incomplete. Rerun `lake build 2>&1 | tee log` alone and recount before sizing the work.

## Static scan (grep over Nano, Spec, Arm, bridge/Bridge; independent of the build)

| pattern | count | where |
|---|--:|---|
| `set_option linter.unusedVariables false` | 102 | file-wide: SelfHost/Cert 74, Arm/apc/Blocks 28, Base/Riscv 23 (all linter options together) |
| `set_option linter.unusedSimpArgs false` | 31 | |
| `set_option linter.unnecessarySimpa false` | 5 | |
| `set_option linter.deprecated false` | 2 | bridge FullPInh, ItTab (both `… in`) |
| `set_option linter.unusedSectionVars false` | 1 | |
| linter options scoped with `in` | 8 of 142 | the other 134 are file-wide |
| `set_option maxHeartbeats` | 112 | 4000000 ×81, 1000000 ×9, 2000000 ×6, 400000 ×2, **0 ×14**; 20 scoped with `in` |
| `set_option maxRecDepth` | 177 | 100000 ×156, 1000000 ×12, 200000 ×8 |
| `set_option backward.isDefEq.respectTransparency false` | 11 | Nano/Parser/ParRun*, ParInvRun |
| `set_option hygiene` | 23 | |
| `Elab.async false`, `cleanup.letToHave false` | 1 each | Expr/CLean, Codegen/GenTop |
| `#print axioms` | 108 | Arm/apc 76, bridge 13, Nano/Main 11, SelfHost 5 |
| `#check` | 51 | all in Nano/Main/REVIEW.lean (the review file; intended) |
| `#guard` | 80 | ParSpec 45, Tests/NatEncTemplates 31, Expr/Eval 3, Tests/OwnNV 1 (tests; silent) |
| `#eval`, `#reduce`, `set_option trace/profiler` | 0 | (27 `#eval` exist under Testing/, outside the build) |
| `sorry` (code) | 0 | 4 hits, all in comments saying "no sorry" |
| `native_decide` (code) | 0 | 2 hits, both comments |
| `@[deprecated]` declared here | 0 | |
| lakefile linter options | none | root and bridge set only `--tstack`, root also `--threads=2` |

Points from the scan that need a look, not a mechanical change:
* `maxHeartbeats 0` file-wide in 14 files (10 under Nano/Base/Riscv/Steps, Back/Halt, Expr/CNat, CLean, CExpr): no
  limit at all, so a regression there shows as a hang, not an error. A large finite number fails visibly.
* 92 of 112 heartbeat settings and 134 of 142 linter settings are file-wide. File-wide `linter.* false` hides new
  warnings in those files; this is why Cert/, Arm/apc/Blocks and Base/Riscv show almost nothing above. Acceptable
  for generated files (Cert), a choice for the hand-written ones.
* `backward.isDefEq.respectTransparency false` (11 files) is a compatibility switch that a later Lean may remove.

## Suggested order (estimate of effect on the warnings seen so far)

1. One-line `set_option linter.unusedSimpArgs false` in SafeRun.lean, or apply its hints: −1637 (33%).
2. Rename the six deprecated names, build: −2117 (42%). Five files carry 1303 of them.
3. Remaining simp-argument hints in proof files: −670.
4. Decide the policy for nano source files (474). Until then they stay.
5. Small rest: 69 unused variables, 44 section variables, 1 simpa.

## Not covered

* Root build incomplete (see top): about 440 own modules not compiled in this run.
* Arm/apc and Main/ were not built (Main is another reviewer's area; Arm/apc needs the DeepMind model).
* I did not test any fix; "safe mechanical" means safe by the linter's own description, pending a rebuild.
* I did not verify the statements of `ite_eq_left` / `ite_eq_right` / `dite_eq_left` against the old names.
