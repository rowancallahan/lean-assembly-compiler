# TEST_AUDIT: which tests does the gate run? (keep_round1_testaudit, base a22516d6, 2026-12-27)

Three tests had gone stale because nothing ran them (`syntax_regress.py`, `align/run.sh`, `strictgaps/expected.txt`). Now every test file under `Testing/` is either in a
step of `main_checks.sh` or in `Testing/scripts/not_in_gate.txt` with a reason, and the gate fails otherwise. No compiler change.

| | before | now |
|---|--:|--:|
| test files (scripts, Lean drivers, expected-output files) | 280 | 282 |
| run by a gate step | 82 | 124 |
| not run: tool, not a test | | 87 |
| not run: proposed for deletion (nothing deleted) | | 67 |
| not run: data a step uses in a way the check cannot see | | 4 |

**No test found a wrong accept or a wrong value.** Every failure was a stale test.

## 1. New in the gate
* **`regress`** (default, **80 s** on 4 cores): `test_registry.py`, then the 18 tests of `Testing/scripts/regress.sh`.
* **`regress_slow`** (with `FEAT=1`, **8.5 min**): 10 tests: the strictgaps probes, the hand-written probes, the ARM encoder check, the fuzzers.
* **`TERMS=full`** also runs `check_E.sh` (**14 min**): the self-hosted emitter writes the same bytes as the reference emitter. No other step tested that.

To add a test: one line in a table of `regress.sh`. `python3 Testing/scripts/test_registry.py --list` prints every test file with its steps. The check searches for file names in
the gate's scripts: it catches a forgotten test, it does not prove that a test runs.

## 2. Tests that were run by nothing
Accept/reject and values against Lean or a model:

| test | on a22516d6 | now |
|---|---|---|
| `fuzz/syntax_regress.py` (91 cases) | 11 fail: section 3 | fixed, `regress`; with real Lean (`--lean`) in `regress_slow`. It also refuses an argument it does not know |
| `strictgaps/run.sh` (955 probes) | 272 verdicts changed | all 272 are valid programs that the number rule refuses; `expected.txt` updated, `regress_slow` |
| `examples_syntax/run_syntax.sh` | both examples refused | fixed: one `let` needs its type; `open`, a named `section` and `namespace Demo` were never accepted since the frame rule; `regress` |
| `align/run.sh` | could not start | fixed: it looked for `Arm/apc`; the programs and their values are right; `regress` |
| `fuzz/feat_hand/*.txt` (503 probes in 12 files) | pass | `regress_slow` (`base_gaps.txt` was in `numrule` already) |
| `nn_triage/extra_probe.py` (155), `listparam/run.py` (15), `examples/run_examples.sh` (9) | pass | `regress` |
| `run/validate.py`, `boot/neg_widths.py`, `fuzz/owndiff.py`, `denotes_real/RdFacts`, `LenNFacts` | pass | `regress` |

The compiled compiler and the machines:

| test | on a22516d6 | now |
|---|---|---|
| `parcap/cap_regress.py` | failed | fixed: 80 MiB of work memory is too little for today's compiler; `regress` |
| `run/fuzz/stress.py` | 1 difference, and exit code 0 | fixed: the memory limit was the constant 73 MiB; it is measured now (385 MiB). It exits 1 on a difference; `regress_slow` |
| `parcap/def_cap.py`, `self_x_pad.sh`, `fuzz/alias_regress.sh`, `scalar_free_regress.sh`, `native_arm/fuzz_native.py`, `arm/test_arm.sh`, `cross_check.sh`, `arm-qemu/cmp/check_cmp.py` | pass | `regress` |
| `arm/check_armenc.sh`, `arm/fuzz/{fuzz_arm,rvfuzz,rvsem}.py`, `fuzz/armfuzz.py`, `run/fuzz/fuzz.py` | pass | `regress_slow` |

## 3. The 11 cases of `syntax_regress.py`
All are valid Lean, refused on purpose by the number rule (NUM_RULE.md). **Writing `: UInt64` on the `let`s fixes all 11**, checked with nano (RISC-V, ARM) and Lean.
Each case is now two: the old text must be refused, the typed one accepted.

| case | why it is refused |
|---|---|
| `let k := 5; n + k`; `let k := 65; n >>> k` | a `let` on a plain number makes it a `Nat` (rule 3) |
| `let q := (if c == 0 then 97 else (if c == 1 then c else c >>> 2)); q` | plain number in `then`, shift in `else` |
| 8 cases with `let v := (let (p, q) := (c, c); …); …`, or the same block in an `if` | a block whose type is not known from outside (rule 5) |

## 4. Proposed for deletion (67 files; reasons per file in `not_in_gate.txt`)
* **Cannot run** (`Legacy/`, `Testing/asm`, their data or their drivers are gone): the tests of nano v1/v2 in `Testing/nano/*.py`, `selfrun/`, `selfrun_s3/`, `v2f/`; `v2self/check.sh`,
  `selfcompile.sh`, `inventory.py`, `ref_check.py`; `asm-arm/run.py`, `setup/box.sh`, `dashboard/`, `GenOkGenl.lean`, `genl/SHA256SUMS`. They tested compilers that no longer exist. For today's:
  `selfhost` (fixpoints), `fuzz_lean`, `terms`, `kernels` and `regress` test the same questions.
* **Out of date, and the subject is proved**: `lex2_test`, `par0_test`, `par1_test`, `pardiff.py` with `specrun`/`runrun`, `parspec_diff`, `spec_cmp`.
* **Covered by another test**: `spot_check.sh` and `run_check.py` (by `terms`), `arm/fuzz/fuzz.py` and `bufdiff.py` (by `fuzz_arm.py`, `armfuzz.py`), `boot/qemu_regress.py` and `cg_test.py`
  (by `run/validate.py`), `arm/check_lean.sh` (by `check_armenc.sh`), `cap_test.lean` and `wrap.lean` (by `cap_regress.py`), `GenFragE2E.lean` and `XshC.lean` (by `close_e2e`).
* **Old versions**: `v2self/gen_cert.py`, `ast_dump.lean`, `ast_check.py`, `desugar.py`, `litcheck.lean`.

## 5. Left open
* The number rule makes the random generators weaker: `armfuzz.py` had 5 of 20 programs accepted, `fuzz_arm.py` 5 of 20. They should write the type on their `let`s.
* A small `match` program (`examples_syntax/matchdemo.lean`) needs more than 512 MiB of work memory to compile. It fits in the shipped 1 GiB.
* Not tried in the audit: `sorry_scan.sh` (needs a full root build), `check_D.sh` to its end (over 20 min), `narrow/`, `blockers/`, the by-hand con-leche scripts.
* The full `main_checks.sh` was not run on this branch: the `regress` step was run with the gate's own code, `regress_slow` and `check_E.sh` directly.
