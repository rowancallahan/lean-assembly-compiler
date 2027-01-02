# GATEPRELUDE: prelude check in the gate; unusedVariables in the compiler sources

Branch `keep_round1_gateprelude`, base `keep_round1_final-green` @ 752ec3d0. Lean 4.35.0-rc3, 4 cores / 15 GB.
No change under `Spec/`, no headline statement, no proof, no `sorry`/`admit`/`native_decide`/axiom.

## 1. Gate gap
`Testing/scripts/main_checks.sh` did not run `Testing/denotes_real/check_prelude.sh`, so a rename in the pinned prelude
sources passed the gate and broke `EXP_TINYG`. Two new steps, after `close_e2e`:
* `prelude`: `check_prelude.sh` (sha256 pins, con-leche accepts, PreOk, 2892 constants). SKIP if
  `bridge/.lake/packages/con-leche` is absent.
* `prelude_reexport`: `REEXPORT=1 check_prelude.sh` (TinyG.lean re-exported = pinned tinyg.ndjson). SKIP if
  `leanexport` (lean4export v4.35.0-rc3) is not on PATH. Two steps, not one: without `leanexport` the plain form still runs.
  This step repeats the plain check (the script always ends with it): about 130 s each.
Warning "pinned sources: any edit, including renames, requires re-export and re-pin": `Testing/denotes_real/README.md`
(top) and the header of `check_prelude.sh`. TinyG.lean itself is untouched.

## 2. Warnings
* `build_self_S.py`, `native_arm/build_self_A.py`, `native_arm/build_jarm.py`, `native_x86/build_jx86.py` drop lines
  starting with `set_option linter.` (build_E.py already dropped `set_option`).
* `set_option linter.unusedVariables false` between the last `import` and `namespace C` (no blank line added) in
  NumC, Par1, Own, Lex2, Dsg, Lay, Gen, GenArm, JArm, JArmTop.
* Generated texts, regenerated and compared byte for byte with the base: `self_S.lean` (tracked, no diff), and the
  untracked `self_A.lean`, `self_A_input.txt`, `self_N.lean`, `self_N_input.txt`, `jarm_input.txt`, `self_X.lean`,
  `self_X_input.txt`, `jx86_input.txt`: all identical. `self_S_input.txt`: no diff after the selfhost gate.
* **`generated.sha256` did change, input rows only**: `generated.py` records the sha256 of the generators' INPUTS as
  well, and 7 edited sources + `build_self_S.py` are inputs of group `self-s`. Without re-recording, the `generated`
  step fails. Exactly those 8 `self-s:in` rows changed; no `:out` row changed. It is its own commit
  ("generated.sha256: re-record the 8 self-s INPUT rows"), so it can be dropped or reviewed alone.
* **Not done: `Nano/Lib/Math.lean`** (14 warnings, root package only). It has no extractor: the contract is "prepend
  the file to a program and drop the `--` lines" (`math_diff.py`, `MathE2E.lean`, the file's own header). A
  `set_option` line needs both readers changed, and the `mathlib` step cannot run here (no `../deps`).

Main build (`cd Main && lake build Joint JointLean`), distinct file:line:col:

| | before | after |
|---|--:|--:|
| all warnings | 462 | 53 |
| in the 7 compiler sources of this closure (NumC 120, Par1 98, Own 77, Lex2 43, Dsg 41, Gen 22, Lay 8) | 409 | 0 |

Left (53): unusedVariables 26 (hypotheses, FIXWARN.md), unusedSectionVars 24, unnecessarySimpa 1, unusedName 2.
GenArm, JArm, JArmTop are not in this closure: elaborated here separately (`lake env lean`, `lake build
Nano.Codegen.JArmTop`), 0 warnings. Root build not run (no `../deps/sail-riscv-lean-435`).

## Checks (`Testing/scripts/main_checks.sh`, with `leanexport` on PATH; no `../deps`, so no ROOT=1)
PASS: generated, spec, joint (8 finals, 3 standard axioms), leanchecker, nocap, bridge, close_e2e,
prelude (ACCEPTED, 2892 constants, PreOk true), prelude_reexport (re-export reproduces tinyg.ndjson),
selfhost (SELFHOST GATE PASSED: fixpoints hold), fuzz_lean, fuzz_qemu, fuzz_j, leanc.
SKIP: arm (ARM=1, no DeepMind model), x86 (X86=1, no Kraken), rv and root (ROOT=1, no deps), mathlib (no deps),
nk_lean (not in tree).
