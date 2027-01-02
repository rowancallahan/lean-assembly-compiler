# BUILD_SPEED — time per iteration, 2026-12-26

Base: `keep_round1_final-green @ 52b8f82f`. Branch: `keep_round1_buildspeed`.
Machine: 4 cores / 15 GB, Lean 4.35.0-rc3, `../deps/sail-riscv-lean-435` @ dc3e7a5e, `../deps/kraken` @ 120924f9,
con-leche 3b37939f.

Scope: import lines, one module split (declarations moved verbatim), one lakefile setting, the order of
`main_checks.sh`. No statement, proof, table, generated file, binary or Spec file changed; no new axiom / `sorry` /
`native_decide` / require. `generated.py --check`: 222 rows as recorded (no `:in` or `:out` file touched).

## 1. Summary and profile of the base

| what | base | new |
|---|---|---|
| `ROOT=1 X86=1 main_checks.sh`, cold (§4) | 6893 s | 4293 s |
| rebuild of `Joint JointLean` after an edit of `Nano/Lexer/Lex2Sound.lean` (§3) | 210 modules, 234 s | 11 modules, 32 s |
| rebuild of `Joint JointLean` after an edit of `Nano/Parser/Par1.lean` (§3) | 260 modules, 259 s | 69 modules, 79 s |
| modules downstream of a lexer file (mean over `Nano/Lexer/*`, all source modules) | 231 | 126 |
| modules downstream of a parser file (mean over `Nano/Parser/*`) | 100 | 78 |
| `cd Main && lake build Joint JointLean`, cold | 840 s; Σ module times 2824 s (ours 1586, con-leche 1238); critical path 236 s | not changed by this branch (CPU-bound; joint step 728 → 633 s) |

Findings:

1. The cold build is CPU-bound (critical path 236 s of 840 s). Import cuts do not help it; they help the rebuild after
   an edit, which is what a feature branch pays each iteration.
2. `Nano/Main/Sem.lean` was the hub: it imports the lexer proof `Lex2Sound` (40 s, the slowest module of the closure),
   `MainTokWF`, `ParSerLen`, `ParInv`, and 356 modules import it (directly or not). Of those, 2 use its lexer facts
   (`Compile`, `TopOn`); the rest use `mC`, a stage hypothesis, or only `SemCore` through it. `Nano/Expr/Correct.lean`
   imported `Sem` for `SemCore` alone, which put the whole bridge (`Bridge.*`, ~180 modules) behind every C stage and
   every lexer/parser proof `Sem` imports.
3. `main_checks.sh`: con-leche was built twice (Main/bridge share one copy; the root package had its own: 526 modules,
   732 s of module time at 2 threads in step `rv`). `leanchecker` is one core for ~7-10 min per replay and ran 4 times
   in the foreground (Joint, JointLean, JointCloseX86, JointCloseRV) with 3 cores idle. Steps `rv` and `root` ran the
   whole root closure at a pool of 2 because three modules need ~12.7 GB each.
4. Lake compares output hashes: a comment-only edit rebuilds 1 module. All "rebuild" numbers below are for an edit that
   changes the `.olean` (a theorem appended).

Tool: per-module true dependencies are read from the `.olean` files (which modules own the constants a module's
constants mention; equation lemmas and other on-demand constants are attributed to the function's module). `lake shake`
does not run here (it needs `module` files). The scripts are not committed (one-off; method in this section).

## 2. What changed

| file | change |
|---|---|
| `Nano/Main/SemDefs.lean` (new) | `mC`, `mC_ne`, `ParStage`, `LinearK`, `BndP`, `OwnStage`, `BndStage`, `o41_ne`, `u10_ne`, `g41_nil`, `refParse_nil`: moved verbatim from `Sem.lean`. Imports the C stages and `ParInv`, `ParTokWF`, `OwnSpec`; not `Lex2Sound`, `MainTokWF`, `ParSerLen` |
| `Nano/Main/Sem.lean` | keeps the lexer facts (`op_ne` … `lexes_len`), text untouched and in place (a concurrent edit of those lemmas merges cleanly); import list unchanged plus `SemDefs` (scripts under Testing/ import `Sem` for `SemCore`, §4) |
| 21 files, import lines only | unneeded imports of `Nano.Main.Sem`, `Nano.Main.Compile`, `Nano.Run.NdTop2`, `Nano.Run.ArmEncOK`, `Nano.Run.JArmBits` dropped; the modules actually used imported instead. List: `Nano/Expr/{Correct,CExpr,EvalEmit}`, `Nano/Main/{Compile,DBStageE,NativeNano,SemSelf}`, `Nano/Codegen/DBNode`, `Nano/Run/{GenRun,JArmBitsL4b,JArmView,NoW,RunsShift,StartCode,TmGood}`, `Nano/SelfHost/Bridge/{MainTy,SemXSelf}`, `Nano/SelfHost/Cert/Rules`, `Nano/Tests/MainWitness`, `Arm/apc/Blocks/ArmDM` |
| `bridge/lakefile.toml` | `Nano.Main.SemDefs` added to the `NanoExpr` globs |
| `lakefile.toml`, `lake-manifest.json` | `packagesDir = "bridge/.lake/packages"`: the root package uses the con-leche checkout and build of Main/ and bridge/ (same rev, same toolchain; as `Main/lakefile.toml` already does) |
| `Testing/scripts/main_checks.sh` | (a) `leanchecker` replays run beside the following steps: step `leanchecker` (Joint and JointLean side by side) in the background from the joint step to the end of the x86 step; the x86 replay beside the x86 native checks; the JointCloseRV replay is its own step `rv_leanchecker`, in the background from the end of step `root` to the end of step `leanc`. (b) steps `rv` / `root`: pool `ROOT_JOBS` default 4 (was 2), the three ~12.7 GB modules (`ROOT_HEAVY`: `Cert.Defs55`, `Expr.SelfSrc`, `Main.SelfC`) built alone first, as `ARM_HEAVY` in step `arm` |
| docs | `Nano/Main/README.md`, `Nano/Lexer/README.md`, `Nano/Ownership/README.md`, `Testing/TRUST.md`, `Testing/notes/LAYOUT.md`, `Testing/notes/TRUST_READ.md` (file name of `mC`) |

No check is weakened: every command of the gate still runs with the same arguments and the same pass condition; a
background step that does not print a PASS or SKIP line is a FAIL. Unchanged: headline statements and axiom lists
(steps joint, x86, rv, root/review_axioms below).

Selection of the import edits: greedy on "seconds of modules to rebuild after touching one source file", stopped at
< 0.3 % gain per edit. Minimizing every import list (276 files) gives 124 instead of 126 for the lexer mean, so the
remaining 250 files were left alone.

## 3. Rebuild after an edit

Measured, `cd Main && lake build Joint JointLean` after appending a theorem to the file:

| edited file | base: modules rebuilt / wall | new: modules rebuilt / wall |
|---|---|---|
| `Nano/Lexer/Lex2Sound.lean` | 210 / 234 s | 11 / 32 s |
| `Nano/Parser/Par1.lean` | 260 / 259 s | 69 / 79 s |

From the import graph (modules downstream of the file; left: all 869/870 source modules, right: Joint closure):

| file | all, base | all, new | Joint, base | Joint, new |
|---|---|---|---|---|
| `Nano.Lexer.Lex2Spec` | 701 | 694 | 347 | 348 |
| `Nano.Lexer.Lex2` | 365 | 150 | 211 | 20 |
| `Nano.Lexer.Lex2Sound` | 361 | 59 | 209 | 10 |
| `Nano.Lexer.Lay` | 362 | 147 | 209 | 18 |
| `Nano.Lexer.Dsg` | 361 | 146 | 211 | 20 |
| `Nano.Lexer.DsSpec` | 258 | 249 | 194 | 194 |
| `Nano.Lexer.MainTokWF` | 358 | 55 | 210 | 11 |
| `Nano.Lexer.ParTokWF` | 362 | 70 | 214 | 23 |
| `Nano.Parser.ParSpec` | 692 | 685 | 342 | 343 |
| `Nano.Parser.Par1` | 408 | 193 | 258 | 67 |
| `Nano.Parser.ParInv` | 404 | 112 | 256 | 65 |
| `Nano.Parser.NumC` | 367 | 152 | 217 | 26 |
| `Nano.Parser.ParInduct` | 358 | 94 | 210 | 41 |
| `Nano.Parser.ParSerLen` | 357 | 54 | 209 | 10 |
| `Nano.Codegen.Gen` | 476 | 282 | 237 | 52 |
| `Nano.Ownership.Own` | 372 | 176 | 223 | 50 |
| `Nano.Main.Sem` | 356 | 53 | 208 | 9 |

Mean number of downstream modules per file:

| closure | `Nano/Lexer/*` | `Nano/Parser/*` | `Nano/*` |
|---|---|---|---|
| all source modules | 231.3 → 126.3 | 99.5 → 78.1 | 70.3 → 58.8 |
| Joint + JointLean | 183.2 → 77.6 | 39.6 → 30.6 | 59.4 → 43.5 |
| JointCloseRV (root headline) | 195.0 → 84.0 | 46.1 → 34.8 | 57.6 → 43.7 |
| JointCloseX86 | 212.6 → 96.8 | 62.9 → 44.3 | 76.4 → 57.9 |

What is left is real: the spec files (`Lex2Spec`, `ParSpec`, `DsSpec`, `LaySpec`) are used by nearly everything, and
the C stages (`Lex2`, `Par1`, `Gen`, ...) are used by `mC` and by the self-host certificate.

## 4. Gate, cold, before / after

`ROOT=1 X86=1 Testing/scripts/main_checks.sh`, fresh worktree, every build dir empty (con-leche, Sail RV model and Kraken
included), nothing else running. Base @ 52b8f82f; new, cold @ 1ff5ea6; new, re-run @ 319cab5 on the same worktree with
the build dirs kept (319cab5 = 1ff5ea6 + the import list of `Sem.lean` restored, see below).

| step | base, cold (s) | new, cold (s) | new @ 319cab5, warm | result @ 319cab5 |
|---|---|---|---|---|
| generated | 0 | 0 | 0 | PASS — 222 inputs/outputs as recorded |
| spec | 0 | 0 | 0 | PASS — 16 files |
| joint | 728 | 633 | 4 | PASS — 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker (Joint, JointLean) | 866 | 522, background | 427, background | PASS |
| nocap | 2 | 1 | 1 | PASS |
| bridge | 224 | 228 | 0 | PASS |
| close_e2e | 27 | 25 | 27 | PASS — 16/16 fragments, PreOk true |
| prelude | 134 | 128 | 130 | PASS |
| prelude_reexport | SKIP | SKIP | SKIP | SKIP — no `leanexport` |
| arm | SKIP | SKIP | SKIP | SKIP — needs ARM=1 (S5) |
| x86 | 742 | 640 | 459 | PASS — 28397 instructions, 0 mismatches |
| rv | 1935 | 1706 | 126 | PASS — axioms = pinned C_correctLO list (77) |
| rv_leanchecker (was inside rv) | — | 480, background | 480, background | PASS |
| root | 1549 | 334 | 5 | PASS — 8 theorems, axioms as pinned |
| selfhost | 77 | 82 | 77 | PASS |
| fuzz_lean | 149 | 155 | 147 | PASS — 79 probes, 0 FAIL, 5 narrow |
| fuzz_qemu | 48 | FAIL (25) | 42 | PASS — OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | 28 | 24 | 24 | PASS — 344 pairs |
| mathlib | 112 | FAIL (57) | 104 | PASS — 728 cases |
| leanc | 272 | 255 | 10 | PASS |
| nk_lean | SKIP | SKIP | SKIP | SKIP — not in this tree |
| **wall** | **6893** | **4293** | 1232 | exit 0, no FAIL |

Cold wall: 6893 → 4293 s (−38 %); about 4370 s with the two failed steps at their passing times.

The two FAILs of the cold run @ 1ff5ea6: `Testing/nano/v2self/fuzz/semrun_batch.lean` imports `Nano.Main.Sem` and uses
`NanoMain.Sem` (SemCore) through it; at 1ff5ea6 `Sem.lean` no longer imported `SemCore`. Fix (319cab5): `Sem.lean` has
its original import list back plus `SemDefs`. This costs nothing: the modules that still import `Sem` (`Compile`, `TopOn`
and above) use those modules anyway. Then every script `.lean` file outside the lake libraries whose import closure
shrank (22 files under Testing/) was elaborated on base and on 319cab5: same exit code and same errors for all 22
(the errors are missing inputs, e.g. `batch: set MANIFEST`).

Where the time went:

- rv + root: 3484 → 2040 s. con-leche is no longer built for the root package; pool 4 instead of 2. The heavy modules
  moved from step `root` to step `rv` (`root_heavy` runs first there), so compare the sum.
- leanchecker: 866 s in the foreground → 0 s of wall (it ends before the x86 step does). The x86 and RV replays overlap
  the native checks and the selfhost / fuzz / mathlib / leanc steps.
- joint: 728 → 633 s; same modules, run-to-run noise plus a shorter critical path (not claimed as a gain).

## 5. Not done, with reasons

| item | why not |
|---|---|
| speed up `Lex2Sound` (40 s), `DsSound`, `ParRunSmall`, `ParInvHdr`, `NumPLw` | lexer/parser content, being edited by other sessions; ideas are in FE_SPEED.md §5 and PROOF_SPEED.md §4 |
| `Bridge.Close.LoopNoCEmit` (31 s), `Close.Prefix` (24 s) | profiled: no single declaration dominates (tactic 21 s, kernel 11 s over many `decide`); PROOF_SPEED.md §4 has the per-name-fact idea |
| move `LexSpec.blockEnd_le` out of `Lex2Sound` | would let `Sem` drop `Lex2Sound` entirely; it is an edit of a lexer file. With the split only `Compile`, `TopOn` and what imports them still wait for `Lex2Sound` |
| share the Nano / Bridge `.olean` files between `Main/`, `bridge/` and the root package | three packages, three build dirs. Lake's artifact cache is per package (tested: a second package with the same sources and arguments rebuilds) |
| drop `leanchecker --fresh Joint` (JointLean imports Joint, so its replay covers it) | would save one core for ~8 min; left as is, it is a check. **Changed 2026-12-27:** see below the table |
| cold build of Main | CPU-bound; 44 % of the module time is con-leche (dependency) |

**Since 2026-12-27** the gate replays `JointAccept`, `JointAcceptRV`, `JointAcceptX86` and `JointAcceptDM` (no step replayed them
before), and no longer `Joint`, `JointCloseRV`, `JointCloseX86` and `JointCloseDM`. Reason: `leanchecker --fresh M` replays every
constant of `M` and of everything `M` imports, and the first four import the last four, so the same constants are checked and
about 10 min of one core per dropped replay are saved. `Joint` had been kept on purpose, as a check of its own, because nothing
ensured that another replay covers it. Now `replay` in `main_checks.sh` ensures it: before each of these replays it loads the
built module and FAILs unless `Joint.nano_theorem` and the target's `nano_theorem_*` are imported theorems, each declared by the
expected module.

## 6. Notes for other branches

- A new module that needs only `mC` or a stage hypothesis: `import Nano.Main.SemDefs`. `import Nano.Main.Sem` only for
  `lexes_len` and the other lexer facts. For `Sem` / `κC` / `defMean`: `Nano.Main.SemCore`.
- `bridge/lakefile.toml` lists the Nano modules of the bridge closure by name: a new Nano module imported there must be
  added to the `NanoExpr` globs.
- Memory: `ROOT_HEAVY` in `main_checks.sh` must list every root module above ~8 GB. Measured peaks (RSS): `Cert.Defs55`
  12.7 GB, `Expr.SelfSrc` 12.9 GB, `Main.SelfC` 12.6 GB; next `Expr.CExpr` 4.8 GB. `Cert.Defs54` is no longer heavy (2 s).
  **Newer, 2026-12-27, b07d376e (structures in the front end), 2 threads:** `Expr.SrcFacts` 12.2 GB (683 s), the certificate
  of `C.g56` (`Cert.Defs86`) 11.3 GB (113 s), `Expr.CExpr` 8.6 GB (120 s), `SrcLink.Chk*` at most 4.7 GB, `Expr.SelfSrc` 3.1 GB,
  `Main.SelfC` 1.5 GB. Sampled every 5 s, so the real peaks can be higher. `CExpr` is above the ~8 GB limit
  and is in `ROOT_HEAVY` since this measurement; `SelfSrc` and `SelfC` no longer need to be there for their memory.
  `ROOT_JOBS=2` restores the old pool.
  **2026-12-29, 672 defs, 2 threads, `ru_maxrss`:** `CExpr` and `SrcFacts` had both reached 13.7 GB, where a 15 GB container kills
  them (it did, four times). `CExpr` is 6.6 GB now: its peak was the check that no two def names are equal, string against string;
  the names are numbers now (`numS`). `SrcFacts`: its largest check, `noFun`, 12.4 GB (`FunSpec.plain`); the others 10 to 11.2 GB
  each, a cost of reading C's 286,411 words once. It grows with C: next, split them over parts of `SrcGen.W0`.
- ARM (not built here, step `arm` SKIP): touched files in the ARM closure are listed in §7.

## 7. ARM-closure files touched (not rebuilt here)

`Arm/apc/Blocks/ArmDM.lean` (one import added: `Nano.Run.NdTop2`, which it reached through `Nano.Run.StartCode` before;
its import closure is unchanged). `Nano.*` files of §2 (Arm/apc/lakefile.toml: `Nano.Parser.+`, `Nano.Lexer.+`,
`Nano.Expr.+`, `Nano.Main.+`, `Nano.SelfHost.+` and module names; `Main/lakefile-arm.toml`: `Nano.+`): `Nano/Main/{Sem,SemDefs,Compile,
DBStageE,NativeNano,SemSelf}`, `Nano/Expr/{Correct,CExpr,EvalEmit}`, `Nano/Codegen/DBNode`, `Nano/Run/{GenRun,JArmBitsL4b,
JArmView,NoW,RunsShift,StartCode,TmGood}`, `Nano/SelfHost/Bridge/{MainTy,SemXSelf}`, `Nano/SelfHost/Cert/Rules`.
`Nano.Main.SemDefs` is new: covered by `Nano.Main.+` (Arm/apc/lakefile.toml) and `Nano.+` (Main/lakefile-arm.toml).
For the ARM-only sources (`Arm/apc/**`, `Main/JointCloseDM.lean`, 36 modules) the old transitive import closure is kept
(checked on the import graph: none of them loses a module it could see before). The Nano modules of §2 inside the ARM
closure were built here in the root, Main and x86 packages, not with the ARM model.
