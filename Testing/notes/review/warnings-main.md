# Build warnings: Main package (review area `warnings-main`)

Branch `keep_round1_integ2` @ `46e2b4b7`, Lean 4.35.0-rc3, read-only review. No `.lean`, script or existing doc was changed.
Raw list (one line per warning, sorted by file): `Testing/notes/review/warnings-main.txt`.

## What was run

```
(cd Main && lake build Joint JointLean)      # the README headline command; clean checkout, no .lake cache
```

- Result: `Build completed successfully (976 jobs)`. 0 errors. 0 `sorry` warnings.
- **Build time observed: 16m15s wall** (user 50m39s, sys 4m02s) on a 4-core, 15 GB cloud box, cold. This includes
  cloning and building con-leche (544 of the 973 modules). Elan and the toolchain were installed from GitHub first (not timed).
- Slowest modules: `ConLeche.Verify.Cached.DiscC5` 61s, `Nano.Lexer.Lex2Sound` 53s, `ConLeche.Frontend.Scan.Equiv` 49s,
  `ConLeche.Verify.PairM` 41s, `ConLeche.Model.InstallRun` 37s.
- Modules built: 544 con-leche, 210 `Nano.*`, 4 `Spec.*`, 213 `Bridge.*`, `Joint`, `JointLean`.

## Coverage: what this does NOT cover

The Main build compiles 427 of the 860 `.lean` files under `Nano/ Spec/ bridge/ Arm/ Main/`. Not built here, so
**no real warnings were captured** for 433 files:

| not built | files |
|---|--:|
| Nano/SelfHost | 196 |
| Nano/Run | 94 |
| Arm/apc | 40 |
| Nano/Base | 27 |
| Nano/Expr | 17 |
| Nano/Main | 15 |
| Nano/Tests | 10 |
| other (bridge 6, Nano/Codegen 6, Nano/Lexer 4, Spec/ARM 2, Nano/Lib 2) | 20 |

Reason: they belong to the root package (needs the Sail model at `../deps/sail-riscv-lean-435`, absent on this box), to
`Arm/apc`, or to `Main/Side`. Also not run: `lake build Side`, the ARM and x86 lakefiles, `bridge/` standalone, `Testing/`.
For those files only the static counts in the last section exist.

## Totals

5,040 warnings and 23 info messages, in 209 of the 427 built repo files. con-leche printed none.
(lake printed about 190 of them twice; counts here are after removing exact duplicates.)

| kind | count | share |
|---|--:|--:|
| `linter.deprecated` (deprecated lemma name) | 3,596 | 71% |
| `linter.unusedSimpArgs` | 860 | 17% |
| `linter.unusedVariables` | 531 | 11% |
| `linter.unusedSectionVars` | 45 | 1% |
| `linter.unnecessarySimpa` | 6 | |
| `linter.tactic.unusedName` | 2 | |
| info: `#print axioms` output | 23 | not a warning |

Per folder (warnings only):

| folder | total | deprecated | unusedSimpArgs | unusedVariables | other |
|---|--:|--:|--:|--:|--:|
| Nano/Parser | 1,618 | 1,174 | 164 | 276 | 4 |
| Nano/Lexer | 1,019 | 667 | 255 | 97 | 0 |
| Nano/SelfHost (Bridge, SrcLink) | 601 | 554 | 36 | 10 | 1 |
| Nano/Codegen | 581 | 544 | 12 | 23 | 2 |
| Nano/Ownership | 570 | 395 | 87 | 85 | 3 |
| bridge/Bridge | 438 | 176 | 203 | 16 | 43 |
| Nano/Run | 137 | 43 | 70 | 24 | 0 |
| Nano/Expr | 66 | 33 | 33 | 0 | 0 |
| Nano/Main | 10 | 10 | 0 | 0 | 0 |
| Spec, Main/Joint*.lean | 0 | | | | |

## Top 20 files

| # | file | total | deprecated | simpArgs | unusedVars | other |
|--:|---|--:|--:|--:|--:|--:|
| 1 | Nano/Codegen/GenRef.lean | 502 | 490 | 11 | 1 | |
| 2 | Nano/Lexer/DsSound.lean | 474 | 358 | 113 | 3 | |
| 3 | Nano/Lexer/Lex2Sound.lean | 385 | 251 | 134 | | |
| 4 | Nano/Ownership/OwnPLoops.lean | 258 | 197 | 60 | 1 | |
| 5 | Nano/Parser/NumPDef.lean | 132 | 103 | 19 | 10 | |
| 6 | Nano/Parser/NumPLw.lean | 121 | 97 | 18 | 6 | |
| 7 | Nano/Parser/NumC.lean (compiler source) | 120 | | | 120 | |
| 8 | Nano/Parser/NumPCol.lean | 109 | 108 | 1 | | |
| 9 | Nano/Parser/NumPClass.lean | 99 | 90 | 9 | | |
| 10 | Nano/Parser/Par1.lean (compiler source) | 98 | | | 98 | |
| 11 | Nano/SelfHost/Bridge/MainConv.lean | 96 | 86 | 8 | 2 | |
| 12 | Nano/SelfHost/Bridge/MainBridgeNode.lean | 85 | 75 | 7 | 3 | |
| 13 | Nano/Parser/NumPMain.lean | 84 | 80 | 2 | 2 | |
| 14 | Nano/SelfHost/Bridge/MainConvX.lean | 80 | 76 | 2 | 2 | |
| 15 | Nano/Ownership/Own.lean (compiler source) | 77 | | | 77 | |
| 16 | Nano/SelfHost/SrcLink/SrcLink.lean | 77 | 70 | 7 | | |
| 17 | Nano/SelfHost/Bridge/MainConvF.lean | 72 | 66 | 5 | 1 | |
| 18 | bridge/Bridge/GenIte.lean | 71 | 15 | 46 | 2 | 8 |
| 19 | Nano/Ownership/OwnPNode.lean | 64 | 52 | 12 | | |
| 20 | Nano/Ownership/OwnPFrame.lean | 61 | 60 | 1 | | |

The top 4 files hold 32% of all warnings; the top 20 hold 61%.

## Per kind: the fix

### A. Safe, mechanical (about 4,460 warnings, 88%)

**A1. Deprecated names, 3,596.** One rename each. Checked with `#check` on this toolchain: old and new have the same statement.

| old | new | count |
|---|---|--:|
| `if_neg` | `ite_eq_right` | 1,314 |
| `if_pos` | `ite_eq_left` | 999 |
| `if_false` | `ite_false` | 641 |
| `if_true` | `ite_true` | 615 |
| `dif_pos` | `dite_eq_left` | 17 |
| `dif_neg` | `dite_eq_right` | 7 |
| `List.take_succ` | `List.take_add_one` | 2 |
| `List.Sublist.cons₂` | `List.Sublist.cons_cons` | 1 (bridge/Bridge/Gen/DefTab.lean:22) |

Fix: whole-word search and replace over the repo. Checked: no local lemma is named `*.if_pos` etc., no call uses the
explicit argument names of `if_true`/`if_false` (they change from `t e` to `a b`), and all five `lean-toolchain` files pin
the same 4.35.0-rc3, so the new names exist everywhere. Do it repo-wide, not only in the built files: the unbuilt files
hold about 1,090 more uses (static count, includes a few in comments). This one change removes 71% of the warnings.

**A2. Unused simp arguments, 860.** Lean prints the corrected call for each (`[apply] simp [...]`): delete the named
argument. Proof-only change; no statement changes. Risk is low but not zero (a removed argument can matter on a
different goal of the same `<;>` chain only if the linter is wrong), so rebuild after. Largest: Nano/Lexer 255,
bridge/Bridge 203, Nano/Parser 164.

**A3. `simpa` where `simp` closes the goal, 6.** Replace `simpa` with `simp` as hinted:
Nano/Ownership/OwnPProg.lean:149, 154; Nano/Parser/ParRunDef.lean:239; ParRunExprMain.lean:374 (twice); ParTreeOK.lean:158.

### B. Needs a look (about 580 warnings, 12%)

**B1. Unused variables in the compiler's own source, 409 of the 531.**
NumC 120, Par1 98, Own 77, Lex2 43, Dsg 41, Gen 22, Lay 8. These seven files are inputs of
`Testing/nano/v2self/build_self_S.py` (listed in `Testing/scripts/generated.py`), so any edit changes `self_S.lean`, the
committed binaries and `generated.sha256`, and the proofs about these defs. Do not rename with a `_` prefix blindly.
Two patterns:
- match arms that ignore arguments, e.g. `| 0, s, f, v, t, q, b => (o5 s, f)` (Own.lean:129). Replacing a name by `_`
  is valid Lean; whether nano's own parser accepts `_` there and whether the fixpoint still holds must be checked.
- `let z := bsize b + bsize t + ...` with `z` never used (NumC.lean:25, 31). This looks deliberate (it touches every
  buffer). Find out why before removing; if it is for the ownership check, say so in a comment.

Cheapest way to silence without touching the compiled program (estimate: 30 minutes plus one regeneration check): put
`set_option linter.unusedVariables false` at the top of the seven files and make `build_self_S.py` drop `set_option`
lines as it already drops `import`/`namespace` lines. `self_S.lean` then stays byte-identical; only the input hashes
change. `Nano/SelfHost/CertArm/Src.lean` already uses that option.

**B2. Unused variables in proof files, 122.** Spread over 59 files (NumPDef 10, ParSpecTail 8, NumPLw 6,
OwnPBase 6). Many are unused *hypotheses in theorem statements*, for example `(hb' : b < 2 ^ 60)` in
Nano/Ownership/OwnPBase.lean:277, `(hi : i < 4096)` in Nano/Parser/ParInvStep.lean:170, `(hj : j < 512)` in
ParInvHdr.lean:9, `(hdd : dd < 2 ^ 32)` in NumPMain.lean:316. A `_` prefix silences the warning but keeps a hypothesis
the theorem does not need. The honest fix is to delete the hypothesis and fix the callers. The rest are unused pattern
names in match arms (`| g, [], h => h`), where `_` is mechanical and safe.

**B3. Unused section variables, 45** (43 in bridge: GenIte 8, GenBits 7, Close/LoopNoCEmit 7, Close/CasesStep 3).
A `variable (h : ...)` is pulled into a theorem that does not use it, so the theorem carries an extra hypothesis.
Fix as Lean suggests: `omit h in theorem ...`, or narrow the `variable` scope. Each one changes a statement, so callers
that pass the argument must be updated. Small, but not blind.

**B4. `unused name` in `extract_lets w m`, 2.** Nano/Codegen/GenTop.lean:311. Drop the unused names or write `_`.

**B5. Info lines, 23.** `#print axioms` left in built files (bridge 13, Nano/SelfHost/Bridge 5, Nano/Main 3, others 2;
e.g. Nano/Main/SemSelf.lean:122, SemXSelf.lean:201-203). Not warnings. They cost nothing but add noise to every build;
all print only the standard axioms. Remove them only if no gate script reads that output (not checked).

## Static findings (grep, whole repo)

`set_option` lines in tracked `.lean` files: 502.

| option | lines | note |
|---|--:|---|
| `maxRecDepth` | 186 | |
| `maxHeartbeats` | 118 | 81 at 4,000,000; 12 at 2,000,000; 9 at 1,000,000; 2 at 400,000; **14 at 0 (no limit)** |
| `linter.unusedVariables false` | 102 | 100 are file-wide in files this build did not compile (mostly generated `Nano/SelfHost/Cert/Defs*.lean`) |
| `linter.unusedSimpArgs false` | 31 | Arm/apc/Blocks 16, Nano/Base/Riscv 12, Nano/Run/ArmRA* 3 |
| `hygiene` 23, `autoImplicit` 20, `backward.isDefEq.respectTransparency` 11 | | |
| `linter.unnecessarySimpa false` | 5 | inside a macro |
| `linter.deprecated false` | 2 | bridge/Bridge/Close/FullPInh.lean:23, ItTab.lean:114 |
| `linter.unusedSectionVars false` | 1 | |

- `maxHeartbeats 0` (file-wide, no limit): 11 files under Nano/Base/Riscv (Back/Halt, Steps/{Branch, GenALU, GenBranch,
  GenMem, GenMul, GenRegs, GenTac, MemStep, Step, WordsBase}) and Nano/Expr/{CExpr, CLean, CNat}. A proof that starts
  to loop there will hang the build instead of failing. Needs a look: replace by a large finite number.
- Heartbeat overrides by folder (files): Nano/SelfHost 76, Nano/Base 11, bridge 6, Nano/Run 4, Nano/Expr 4.
- Only 5 of the 427 built files contain any `set_option linter` line, so the counts above are close to the unsuppressed
  truth for the built part. The opposite holds for the unbuilt part: 100 files switch `unusedVariables` off file-wide and
  31 lines switch `unusedSimpArgs` off, so a root build will under-report those two kinds there.
- No lakefile sets linter options (`weak.linter.*`), so nothing is hidden at package level.
- No `sorry`/`admit` in code under Nano, Spec, bridge, Main, Arm (grep hits are comments only); the build agrees.

## Suggested order

1. A1 rename, repo-wide (one commit, about 4,700 edits by search and replace). Rebuild. Estimate: under 1 hour plus build time.
2. A2 + A3 (866 edits, apply Lean's hints). Rebuild.
3. B1: decide on the `set_option` + generator route or leave as is.
4. B2/B3: go through the roughly 165 unused hypotheses; this is the only part that can change theorem statements.
5. Replace `maxHeartbeats 0`.

After steps 1 and 2 the Main build would print about 580 warnings (estimate), 409 of them the B1 group.

## Not done

- No root-package, `Side`, ARM, x86 or standalone `bridge/` build (models not on this box; time).
- None of the fixes was applied or test-built (read-only review). The A1 name equivalence was checked with `#check` only.
- Whether any gate script parses the `#print axioms` info lines was not checked.
