# GATERV: gaps in the merge gate and the RISC-V headline instance

Branch `keep_round1_gaterv`, from `keep_round1_reviews` @ 85425ee1. Source of the tasks: `Testing/notes/review/`
(spec-main 0.2/4.2/4.5, crosscut 1, arm-x86 1.1/5.1/5.2, scripts-docs 1.2, codegen-expr 1.4/4.2).
No Spec/ file, no Joint.lean statement, no model changed. No sorry / admit / native_decide / new axiom.

## 1. RISC-V instance: `JointCloseRV.nano_theorem_rv`

* `Main/JointCloseRV.lean`: `Joint.nano_theorem` on `Proven.Top.riscv` with `compileC`, `H := NanoMain.C_correctLO`
  (JointCloseX86's style, without the loader premise).
* Built by the ROOT package: `lakefile.toml` gains `require con-leche` (same pin as bridge/ and Main/), lib `BridgeRV`
  (bridge sources) and lib `JointRV` (roots `Joint`, `JointCloseRV`). Not default targets; `lake build JointCloseRV`.
  `lake-manifest.json` now lists con-leche (Sail rev unchanged).
* Result: builds (1229 jobs from cold, about 80 min on 4 cores / 15 GB, with other jobs running); `leanchecker --fresh JointCloseRV` exit 0
  (10.5 min, 3.6 GB).
* **Axioms are NOT the 3 standard ones**, and cannot be: `riscv` is the Sail model, which declares 74 axioms of its own
  (`riscv_f16Add` … float primitives, reservations, `plat_term_write`, …). `nano_theorem_rv` depends on 77 axioms =
  exactly the pinned list of `NanoMain.C_correctLO` in `Testing/scripts/review_axioms.txt` (standard 3 + the model's).
  The joint theorem adds none. The gate step compares with that pinned line.
* Gate: step `rv` (ROOT=1; SKIP 77 without ROOT=1 or without `../deps/sail-riscv-lean-435`).

## 2. ARM step

`s_arm` now prints `#print axioms JointCloseDM.nano_theorem_dm` from a generated file and greps for the 3 standard
axioms (as the x86 step). **Not run here** (ARM=1 needs about 12 GB for single modules; this box has 15 GB): the shell
lines are the same pattern as the tested `rv` step, but the ARM result is unverified.

## 3. Stray-file check

Now also covers `Testing/x86/X86K` and `Testing/x86/Spec` (the globs of `Main/lakefile-x86.toml`).

## 4. spec_check in the gate

`spec_check.sh` passes today (16 files); added as step `spec` (0 s).

## 5. ArmBlockDefs / check_copy.sh

`check_copy.sh` showed a real difference (copy: `aluC` through `OpTab.row`, `.blt` arms in `body` and `validJ`) and
still exited 0 (`diff … && echo` under `sh -e` cannot fail). The copy is the maintained file (it is in the ARM proof;
the original is an unbuilt draft). Header and `Blocks/NOTES.md` now say "started as a copy, diverged, differences
listed"; `check_copy.sh` removed. Comment-only change to the Lean file. The draft
`Testing/nano/v2self/arm/ArmBlock.lean` is untouched.

## 6. E and D (test tools)

Before the change `check_E.sh` FAILED: on its `examples` set, and on 132 of 300 fuzz programs (seed 1). Three causes,
all "E older than the reference", none operator-table arithmetic alone:

| cause | programs (of 300 fuzz) | fix |
|---|---|---|
| operators 8..10 (`^^^`, `/`, `%`): E wrote phrase `14 + op` = `ite`, `Eq`, … | 86 | phrases 52..54 appended to `gen_emitstr.py` (no id moves); E writes `44 + op` for op ≥ 8 |
| G5, non-tail self-call of a fuel loop: E emitted the outer fuel parameter, the reference the fuel binder | 41 + example `fibrec` | node 8 in `e48`: a self-call emits the fuel binder (as CONTINUE does), arguments from parameter 1 |
| E's driver had no desugarer (`t10`): accepted `let x := []` texts that C and the reference reject | 18 | `e99` uses `t10 (s10 x)`; `build_E.py` includes `Nano/Lexer/Dsg` |

D had the operator gap too (heads `HXor.hXor`, `HDiv.hDiv`, `HMod.hMod` unknown): codes 18..20 and phrases 40..42
added (`gen_decstr.py`, `Dec.lean`).

After: `check_E.sh 1 300` passes (C, E, examples, fuzz 122 accepted + 178 rejected, spot check 339/339).
`check_D.sh`: C, D, examples, fuzz (122 sources) pass. One input removed from `check_D.sh`: E's own text. With the
desugarer E's S text is 521 KB and `D.bin` stops with status −2 (nano's buffer capacity) on the whole text; each of
its 339 defs decodes alone. This is a capacity limit of D, not a wrong output; not fixed.

**Not added to the gate**: too slow. `check_E.sh` 4 min (6.6 min with another build running); `check_D.sh` over
25 min (the interpreted reference decoder on C's source alone takes about 12 min). Both were run with a copy of
`lean_run.sh` without `lake env` (plain `lean`), because a root `lake build` was running.

`Nano.Expr.Emit` and `Nano.Expr.Dec` build as Lean (`lake build`, root). `generated.sha256` re-recorded
(`expr-tables` group only).

## 7. Gate run

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` on a 4-core / 15 GB container, Lean 4.35.0-rc3, deps: Sail RV
`keep_round1_deps-rv-regen435` @ dc3e7a5, con-leche 3b37939f, Kraken 120924f9. 94 min.

| step | result |
|---|---|
| generated | PASS [0s] generated files: 222 inputs/outputs as recorded |
| spec | PASS [0s] Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS [1136s] Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS [1042s] leanchecker --fresh Joint, JointLean: exit 0 |
| nocap | PASS [1s] ExprSpec.noCap_iff builds; axioms [propext, Classical.choice, Quot.sound] |
| bridge | PASS [295s] bridge/: lake build BridgeReal: exit 0 |
| close_e2e | PASS [32s] CloseE2E: 16/16 fragments all true; PreOk true (prelude, closePre) |
| arm | SKIP  JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointCloseDM: S5 (Main/lakefile-arm.toml); set ARM=1 to run here |
| x86 | PASS [929s] image_check: jx86_x86.bin: 27939 instructions, 0 mismatches |
| rv | PASS [619s] nano_theorem_rv: axioms = pinned C_correctLO list (77: standard 3 + Sail RV model's); leanchecker --fresh JointCloseRV: exit 0 |
| root | FAIL [762s] memory, not a Lean error: `Nano.SelfHost.Cert.Defs55` (10 GB) next to 3 other jobs reached 14.6 GB and the run's watchdog killed it (exit 143). Re-run of the step's three commands with `LEAN_NUM_THREADS=2`: **exit 0** (`lake build`; CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness; `review_axioms.sh`: 8 theorems, axioms |
| selfhost | PASS [107s] SELFHOST GATE PASSED |
| fuzz_lean | PASS [174s] widen_probe: 79 probes on rv arm x86, 0 FAIL, 5 narrow |
| fuzz_qemu | PASS [50s] qfuzz seed 20261203 n 150 nin 3: OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS [28s] PASS remu: 344 pairs (RISC-V = translated A64 = model) |
| mathlib | PASS [129s] math_diff seed 20261203: 728 cases (681 checked against Lean's own definitions), 4 examples; RISC-V = ARM = Sem = Lean #eval = Python model: OK |
| leanc | PASS [313s] LeanC regenerates identically; CLean (C_lean_all) builds |
| nk_lean | SKIP  nk_lean: DEPFREE's checker, not in this tree |

So: no FAIL other than the memory one, which passes at 2 jobs. `main_checks.sh` has no job limit for the root step
(the ARM step has `ARM_JOBS`); not changed here. The gate ran at 1bbacc5; the later commit touches only D
(`Dec.lean`, `DecStr.lean`, `gen_decstr.py`, `check_D.sh`, `generated.sha256`), re-checked with `generated.py --check`
and `lake build Nano.Expr.Dec`.

Other notes:
* The headers of `Main/Joint.lean` (lists RISC-V and ARM only) and `README.md` line 10 were left as they are, except
  for the file list and build lines (README, Main/README).
* `Main/lakefile.toml`'s `Spec.+` glob, the `#print axioms` lines inside JointCloseDM / JointCloseX86 and the other
  review findings are not touched.
