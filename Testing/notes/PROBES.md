# PROBES: how many probe programs nano compiles (a repeatable count)

Branch `keep_round1_probes`, from `keep_round1_final-green` @ 52b8f82f. No compiler code changed; test data, one script,
one optional step in `main_checks.sh`.

## What is measured
`Testing/scripts/probe_count.sh [OUTDIR]` takes every program under `Testing/nano/probeset/` (plus the 9 examples) and
1. gives the exact file to nano (`Testing/nano/v2self/B2.bin`, run by `run/nanorun.c`): accepted = it produces code;
2. gives `Nano/Main/Prelude.lean` + the exact file to Lean 4.35.0-rc3: accepted = no error;
3. for every program nano accepts, runs the compiled RISC-V code (nanorun) on 16 fixed short inputs and compares the
   output bytes with Lean's `#eval m input`.

It prints one row per bucket and fails (exit 1) only when
* nano accepts a program Lean rejects (**VIOLATION**: nano must be a strict subset of Lean), or
* an accepted program's output differs from Lean's, it traps, or Lean cannot evaluate it (**MISCOMPILE**).

A rejection is not a failure; the counts are the result. `Testing/nano/probeset/baseline.txt` holds the verdict of every
probe on green; each run prints `gained N, lost M` against it with the probe names, so a feature branch can show its gain
(and then refresh the file with `UPDATE_BASELINE=1`). `B2=path` measures another compiler binary.

Needs only `cc`, `python3` and `lean` (elan). No lake build, no QEMU. Unproven test glue.

## Probe sets (507 programs)
* `book` (21): book functions as written (from BOOK_SURVEY_2). `book_u64` (7): the same after the `UInt64` + `m` rewrite.
* `feature` (37): BOOK_SURVEY_2's one-feature probes. Its note says 35; the folder on that branch has 37 files, all are used.
* `ksw` (1): the alignment kernel from `keep_round1_ksw` (only `ksw.lean`; its proof file needs the external lean-align).
* `examples` (9): `Testing/nano/v2self/examples/`, already on green, as a floor.
* `narrow` (432): NANO_NARROWER's probes, written out by `Testing/nano/narrow/probe.py --dump` (new flag; the generator,
  `classify.py` and `xform.py` are copied unchanged otherwise). Sub-buckets are probe.py's classes.

## Baseline on green 52b8f82f (full mode, 61 s on 4 cores)
| bucket | probes | nano accepts | Lean accepts | nano rejects, Lean accepts | both reject | VIOLATION (nano acc, Lean rej) | run = Lean | MISCOMPILE |
|---|---|---|---|---|---|---|---|---|
| book | 21 | 0 | 19 | 19 | 2 | 0 | 0 | 0 |
| book_u64 | 7 | 7 | 7 | 0 | 0 | 0 | 7 | 0 |
| feature | 37 | 13 | 26 | 13 | 11 | 0 | 13 | 0 |
| ksw | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| examples | 9 | 9 | 9 | 0 | 0 | 0 | 9 | 0 |
| narrow (all classes) | 432 | 319 | 413 | 94 | 19 | 0 | 319 | 0 |
| narrow:buf | 9 | 9 | 9 | 0 | 0 | 0 | 9 | 0 |
| narrow:fuel | 11 | 6 | 8 | 2 | 3 | 0 | 6 | 0 |
| narrow:ident | 24 | 22 | 23 | 1 | 1 | 0 | 22 | 0 |
| narrow:ident-fn | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| narrow:ident-let | 10 | 10 | 10 | 0 | 0 | 0 | 10 | 0 |
| narrow:ident-m | 5 | 5 | 5 | 0 | 0 | 0 | 5 | 0 |
| narrow:ident-param | 12 | 11 | 11 | 0 | 1 | 0 | 11 | 0 |
| narrow:if | 32 | 21 | 32 | 11 | 0 | 0 | 21 | 0 |
| narrow:init-arg | 9 | 9 | 9 | 0 | 0 | 0 | 9 | 0 |
| narrow:layout | 38 | 26 | 37 | 11 | 1 | 0 | 26 | 0 |
| narrow:let | 25 | 17 | 24 | 7 | 1 | 0 | 17 | 0 |
| narrow:literal | 25 | 21 | 25 | 4 | 0 | 0 | 21 | 0 |
| narrow:match | 21 | 10 | 20 | 10 | 1 | 0 | 10 | 0 |
| narrow:misc | 13 | 11 | 13 | 2 | 0 | 0 | 11 | 0 |
| narrow:pos-paren | 26 | 24 | 25 | 1 | 1 | 0 | 24 | 0 |
| narrow:rec | 33 | 20 | 33 | 13 | 0 | 0 | 20 | 0 |
| narrow:rec-paren | 38 | 34 | 38 | 4 | 0 | 0 | 34 | 0 |
| narrow:rec3 | 54 | 29 | 50 | 21 | 4 | 0 | 29 | 0 |
| narrow:shift/paren/op | 24 | 18 | 23 | 5 | 1 | 0 | 18 | 0 |
| narrow:typing/paren | 22 | 15 | 17 | 2 | 5 | 0 | 15 | 0 |
| TOTAL | 507 | 349 | 475 | 126 | 32 | 0 | 349 | 0 |

Violations: **0**. Miscompiles: **0** (349 accepted programs, 16 inputs each, all equal to Lean). No input hit a resource limit.

Reading it: no book function compiles as written (19 of 21 are valid Lean here; the other two need `Float`/names this
prelude does not have). All 7 rewritten ones, ksw and the examples compile. Of the feature probes 13 compile, as
BOOK_SURVEY_2 found. Of the narrow probes 319 compile; NANO_NARROWER measured 307 on its older base, the 12 more are the
widenings merged since (hex numerals, CR LF and the like). 94 narrow probes are valid Lean that nano still rejects: this
is the number a front-end branch should move.

## Fast mode and main_checks
`FAST=1`: the small buckets in full and every 4th narrow probe: 183 programs, 19 s on 4 cores. Baseline: nano accepts
110/183, Lean accepts 164/183, 0 violations, 0 miscompiles.
`main_checks.sh`: new last step `probes`, **off by default** (prints SKIP). `PROBES=1` runs fast mode, `PROBES=full` all.

## Things found on the way
* **The compiler's verdict depends on work memory.** With nanorun's default 512 MiB, B2 returns "out of work memory" on
  the 5-line `feature/match_scalar.lean` (still fails at 400 MiB, compiles at 800). The script gives 1024 MiB, the same
  as the QEMU shim (`shim_rv.c`), and asserts the compiler never reports a resource limit. A `match` on a scalar costing
  several hundred MiB of work memory looks like something to look at in the compiler; not touched here.
* `narrow/p417` calls itself twice per fuel step, so its run time doubles per input byte; the fixed inputs are at most
  12 bytes for that reason.

## Limits
* Outputs are compared on 16 short inputs, not proven equal; a difference on other inputs would not be seen.
* Runs use nanorun (the hand-written RISC-V interpreter), not QEMU or the ARM/x86 back ends.
* The detectors were checked once by breaking the prelude on purpose (`put` changed, `bnew` renamed): the script then
  reported 3 violations and 86 miscompiles in fast mode. That change was not committed.
* The book programs are BOOK_SURVEY_2's retyped versions, not extracted from the book.

## Checks run for this branch
`PROBES=1 Testing/scripts/main_checks.sh` in a fresh container (Lean 4.35.0-rc3, qemu-user-static, no `../deps`): no FAIL.
PASS: generated, spec, joint, leanchecker, nocap, bridge, close_e2e, prelude, selfhost, fuzz_lean, fuzz_qemu, fuzz_j,
leanc, probes (20 s: 110/183, 0 violations, 0 miscompiles). SKIP: prelude_reexport (no leanexport), arm (ARM=1 not set),
x86 (Kraken is outside this session's repository access, so X86=1 could not be run), rv / root / mathlib (need
`../deps/sail-riscv-lean-435`), nk_lean.
`ROOT=1 Testing/scripts/main_checks.sh` with the step off (Sail model from `keep_round1_deps-rv-regen435` @ dc3e7a5e at
`../deps/sail-riscv-lean-435`): no FAIL; rv, root and mathlib PASS as well, `SKIP  probes`. Same SKIPs otherwise (arm, x86,
prelude_reexport, nk_lean).
