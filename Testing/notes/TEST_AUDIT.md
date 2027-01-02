# TEST_AUDIT: which tests does the gate run? (keep_round1_testaudit, base a22516d6, 2026-12-27)

Three tests had gone stale because nothing ran them (`syntax_regress.py`, `align/run.sh`, `strictgaps/expected.txt`). Now every test file under `Testing/` is either in a
step of `main_checks.sh` or in `Testing/scripts/not_in_gate.txt` with a reason, and the gate fails otherwise. No compiler change.

| | before | now |
|---|--:|--:|
| test files (scripts, Lean drivers, expected-output files) | 280 | 283 |
| run by a gate step | 82 | 126 |
| not run: tool, not a test | | 87 |
| deleted (section 4) | | 67 |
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

## 4. Deleted (67 files, approved by the owner on 2026-12-28)
The last commit that has them is 0fdf1c300: `git checkout 0fdf1c300 -- FILE` brings one back; the reason per file is in its `Testing/scripts/not_in_gate.txt`.

* **Cannot run** (`Legacy/`, `Testing/asm`, their data or their drivers are gone): the tests of nano v1/v2 in `Testing/nano/*.py`, `selfrun/`, `selfrun_s3/`, `v2f/`; `v2self/check.sh`,
  `selfcompile.sh`, `inventory.py`, `ref_check.py`; `asm-arm/run.py`, `setup/box.sh`, `dashboard/`, `GenOkGenl.lean`, `genl/SHA256SUMS`. They tested compilers that no longer exist. For today's:
  `selfhost` (fixpoints), `fuzz_lean`, `terms`, `kernels` and `regress` test the same questions.
* **Out of date, and the subject is proved**: `lex2_test`, `par0_test`, `par1_test`, `pardiff.py` with `specrun`/`runrun`, `parspec_diff`, `spec_cmp`.
* **Covered by another test**: `spot_check.sh` and `run_check.py` (by `terms`), `arm/fuzz/fuzz.py` and `bufdiff.py` (by `fuzz_arm.py`, `armfuzz.py`), `boot/qemu_regress.py`
  (by `run/validate.py`), `arm/check_lean.sh` (by `check_armenc.sh`), `cap_test.lean` and `wrap.lean` (by `cap_regress.py`), `GenFragE2E.lean` and `XshC.lean` (by `close_e2e`).
* **Old versions**: `v2self/gen_cert.py`, `ast_dump.lean`, `ast_check.py`, `desugar.py`, `litcheck.lean`.

### Data deleted afterwards (50 files, approved by the owner on 2026-12-28)
The last commit that has them is d804fa4dd: `git checkout d804fa4dd -- FILE` brings one back. Files that only the deleted scripts read, or nothing. Found by file name in all scripts, Lean files and build files at 765adfbb; logs under `notes/archive` may still cite them.

| files | bytes | was used by |
|---|--:|---|
| `asm-arm/` (all 4) | 5,901 | input and output of `asm-arm/run.py`, the v1 ARM sort |
| `dashboard/` (both) | 201,454 | page and data of `build.py`, `yield.py` |
| `nano/driver.c`, `nano/elabb_end.tmpl`, `nano/elabb_step.tmpl` | 6,772 | C driver and templates of the nano v1 tests and generators |
| `nano/selfrun/` (all 4), `nano/selfrun_s3/` (both) | 37,521 | logs and cases of two self-runs of nano v1 |
| `nano/v2f/` (all 32) | 8,229 | hand cases of `v2f/fuzz.py`; the comment in `Nano/Main/Prelude.lean` names `Prelude.lean.txt` |
| `nano/v2self/c_source_ast.bin`, `c_source_input.txt`, `self_S_sigs.txt` | 148,773 | an older text of the compiler and its tables |
| **together: 50 files** | **408,650** | |

Not deleted, to check by hand first: 12 exports `denotes_real/tiny*.ndjson` (36 MB, without `tinyg` and `tinyt`). No script names them, but some build the name from a tag, and their README calls the sources pinned.

## 5. The random generators
A refused program tests nothing, and the number rule had made some generators weak. Unmutated programs that nano accepts:

| generator | used by | before | now | what was wrong |
|---|---|--:|--:|---|
| `fuzz/nanogen.py` | `fuzz_native`, `fuzz_jarm`, `armfuzz`, `qfuzz`, `terms`, `check_E`, `check_D` | 39 % | 75 % | blocks as operands, a number left of a shift; a helper named `rd`; `let v := []` without a use (Lean refuses it too) |
| `arm/fuzz/gen.py` | `fuzz_native`, `fuzz_jarm` (`FAM=calls`) | 1 of 24 | 100 of 100 | no types on `let`s, open numbers (`arm/fuzz/typed.py`) |
| `arm/fuzz/fuzz_arith.py` | the same (`FAM=arith`) | 5 of 24 | 100 of 100 | the same |
| `feat_fuzz.py`: `cmp`, `match`, `asc`, `trivia`, `nam`, `lit` | `fuzz_feat` | 40 to 60 % | 40 of 40 each | a def that nano refuses is drawn again, as `mix` did already |
| `fuzz/nanobig.py` | `FAM=big` | 78 % | 78 % | unchanged |

`nanogen.py` wrote types on its `let`s already; missing types were not the cause there. `fuzz_native.py`, `fuzz_jarm.py`, `armfuzz.py`, `fuzz_arm.py`, `qfuzz.py` and `feat_fuzz.py` now fail if nano accepts
less than half of their unmutated programs (from 10 programs on; `fuzz_arm.py` from 5); `run/fuzz/fuzz.py` fails under a third of all, half of which are mutants. `feat_fuzz.py`'s set `u32` is exempt: nano has no UInt32,
the set only looks for wrong accepts. `fuzz_native.py` runs all its 4 families in `regress` now. With the new programs: 0 wrong accepts, 0 wrong values, `terms` 9,603 defs, 0 different.

## 6. Must-reject tests that passed for the wrong reason (step `stages`)
A test that only looks for "no code" also passes when another check refuses the program first. `stage/stages.py` (2 min in the gate) finds out which stage of nano refuses each fixed must-reject text, and compares it with
`stage/stages.txt`. 3,758 different texts are refused, 35 of them safety tests (ownership, capacity, `strictgaps/g*` and `al*`); for these the stage is also written by hand (`SAFETY`). All the checks of the parsed program are
asked, not only the first: a program refused by two of them (`number+owner`) fails the step. The capacities are asked from the compiler itself, the reference front end has none.

How the masked ones were found: Lean's error against nano's stage for each text, and the stage after a type was written on every `let`. 53 were masked:

| tests | meant for | refused by | now |
|---|---|---|---|
| `alias/same_var` (1 of 2) | ownership | number rule: `let b := bnew` with `b` only an argument | `bpush bnew 7` |
| `strictgaps/al3` (1 of 4) | names | operator pass: `max 1 2` | `max (rd x 0) (rd x 1)` |
| `strictgaps`: `wk04 wk05 wk06 wk10 wk12 wk14 wk17 q09 q57 q62 pm52 y05 y24 v12 d22` | number rule | forms nano does not have (`p, q` arms, `.1`, `match n` on the fuel) | the same question in forms it has; `wk06` and `d22` are accepted now, as in Lean |
| `lit_probe`: 36 texts with `decide (…)` | number rule | the pass for conditions, always | `(…)` without `decide` |

Not masked: the capacity tests and all probe scripts of the features. Missing altogether: a program over the 250 words per def (now in `parcap/def_cap.py`: 249 locals run, 250 are refused), and ownership tests besides one
buffer passed twice: 8 pairs `alias/own_*`, each with a twin that differs only in the second use and must be accepted. One of my own first drafts was masked, the twin showed it.
`strictgaps/q10`, `wk13` and the variable fuel in `syntax_regress.py` are refused before the number rule and cannot reach it. A new must-reject test: run `stages.py list DIR`, check its line in the diff.

## 7. A crash is not a refusal (`run/runcode.py`)
Many scripts read "no code" as "nano refuses the text". A compiler that crashed, was killed, ran out of memory or does not exist leaves no code either. `syntax_regress.py` read its compiler's path from the
variable `ARM`; under `ARM=1` it ran a compiler called `1` and reported 31 valid programs as refused.

`run/runcode.py` is the one place that decides now: a refusal is exit code 0 **and** the runner's line `status 1`; anything else without code raises `Crash` and stops the test. Its self-test (step `regress`) plants 19
crashes: cut, empty and missing compilers, a missing shim, a killed qemu, too little memory, no answer.

With a compiler cut to a third, these scripts ended with exit code 0 before: `cmp_probe`, `layout_probe`, `prec_fuzz`, `fuzz_syntax`, `extra_probe`, `amount_probe`. The others failed, because they also have programs
that must be accepted, but reported wrong refusals. All of them stop at the first crash now, and so do `kw_probe`, `match_probe`, `widen_probe`, `letnl_probe`, `feat_fuzz` (with `op_probe`, `prop_probe`, `fun_probe`, `lit_probe`,
`feat_hand`), `syntax_regress`, `fuzz_native`, `fuzz_jarm`, `armfuzz`, `nanofuzz`, `accept.py`, `run/fuzz/fuzz.py`, `listparam`, `alias_regress.sh`, `diff_run.sh`, `cross_native.sh`, `cap_regress` and `neg_widths`.
Unchanged, because they check the status line or accept nothing but code: `bufdiff.py`, `fuzz_arm.py`, `qfuzz.py`, `strictgaps/run.sh`, `probe_count.sh`, `def_cap.py`, `run_kernels.py`, `math_diff.py`, `varshift_diff.py`,
`test_arm.sh`, `test_jarm.sh`, `test_jx86.sh`. Other compilers for `syntax_regress.py`: `B2_BIN`, `GA_BIN`.

## 8. Left open
* `check_D.sh` (the self-hosted decoder, 23 min) stopped with no message: C's emitted text is 601 KB now, over the decoder's buffer. Fixed: C's text goes through in two halves. All 451 defs of C, the decoder's own text,
  9 examples and 30 fuzz programs agree with the reference.
* `sorry_scan.sh` ran out of memory (13.8 of 15 GB). It visits each constant once now: 22 s for 630 modules, 60,226 constants, no `sorryAx`; a `sorry` in a theorem, a `decreasing_by` or an `opaque` is found, also through
  another module. It runs in the gate's `root` step (`ROOT=1`).
* The decoder's text of a program with a typed `let` contains the internal name `@`, which nano's lexer refuses: it cannot be read back (18 of 30 fuzz programs). The bytes are the reference's.
* A small `match` program (`examples_syntax/matchdemo.lean`) needs more than 512 MiB of work memory to compile. It fits in the shipped 1 GiB.
* Not tried in the audit: `narrow/`, `blockers/`, the by-hand con-leche scripts.
* The full `main_checks.sh` was not run on this branch: the `regress` step was run with the gate's own code, `regress_slow` and `check_E.sh` directly.
