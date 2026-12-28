# GATE_FAULTS: can each step of main_checks.sh fail?

Every step got at least one real, planted fault in a throwaway copy of the repo (@ 8c5ecf9b), plus a control run without one; steps marked "part" had only
their checking part tested. A fault counts as caught only if the step fails for the expected reason. No step hid a real failure on green.

Faulty compilers (built from C's own source, or 3 instructions of assembly): **R** refuses every text, **A** accepts every text, **M1** `%` signed instead of
unsigned, **M2** `^^^` becomes `|||`, **M3** `>>>` signed, **N** no ownership check, **C1** wrong status at the capacity.

## 1. What could not fail, and is fixed

| step | fault that passed | fix |
|---|---|---|
| joint, rv, arm, x86 | **`(_cheat : False)` added to a headline**: PASS, axioms as pinned, and leanchecker cannot see it either | `headline_pin.sh`: the 34 statements, as Lean elaborates them, are pinned |
| the same | a conclusion weakened to `.. ∨ True` | the same |
| bridge | a `sorry` in a theorem that nothing uses (Lean only warns) | `sorry_scan.sh` also covers `bridge/` and `Main/` |
| fuzz_lean | `fuzz_syntax.py`: 36 MISMATCH, exit 0; 26 of 120 programs compared | found by CONSOL-A too, fixed on batch_next8 |
| fuzz_lean | `prec_fuzz`, `layout_probe`, `cmp_probe` passed with R (the step still failed, through its other scripts) | a minimum; the valid programs nano may refuse are listed by name |
| fuzz_j | M2 passed: 32 of 35 programs with `^^^` give the same output when it is broken, most ignore their input | the generator `arith` with a model joins the step; it lacked `/ % ^^^` |
| numrule | a crash on `base_gaps.txt` counted as "all refused" | the number of verdicts is checked |
| numrule | `dense.py`, `accept.py`: no minimum of accepted programs (by reading) | minimums |
| varshift, regress | `amount_probe`, `nn_extra` passed with R (as above) | minimums |
| regress_slow | `feat_hand` passed with R: 517 programs refused, "0 findings" (the step still failed, through its other scripts) | a minimum: a quarter accepted; the good compiler has 228 |
| regress_slow | `check_armenc` passed with R: it takes its samples from compiled code, 1,421 instructions instead of 19,268 | every example must compile, at least 10,000 instructions |
| all | a missing dependency: SKIP, "no FAIL", exit 0 | a SKIP that `ALLOW_SKIP` does not name fails; the last line names the skipped steps |
| (selfhost) | `test_native.sh`: a failing `cmp .. && echo` does not stop it; the step failed all the same, it looks for the text | `;` |
| generated | a changed byte in `GA_arm.bin` (selfhost catches it) | its SHA256SUMS and `B2.sha256` are checked |

## 2. The statement pin

`Testing/scripts/headline_pin.sh` prints each theorem's statement with full names and a hash of the term, and compares it with
`headline_statements.txt`: **changing that file is the owner's decision**. It covers the 16 finals of `joint` and 6 theorems per target (headline, `compiled`, 4 for runs that
stop); 2 to 3 seconds per call.

It cannot fail on a changed *definition* under a statement, which happens in every batch. Instead it reports it: `headline_defs.txt` has a hash for each of the about
3,100 definitions of this repo that a statement reaches, and one hash per package for Lean, con-leche and the machine models. The gate prints at its end, for example,
`REPORT definitions under the headline, changed since headline_defs.txt: 1: NanoMain.capStatus`. A theorem counts by its statement, not its proof. `--pin-defs` records a new state.

## 3. All steps

| step | caught | not caught, and why |
|---|---|---|
| generated | R, A, M1, M2; LeanC edited; a reserved word dropped; GA_arm byte (new) | |
| spec | a file edited, added, removed; FROZEN empty | |
| joint | `sorry`, a new axiom; False added, weakened conclusion (new) | |
| nocap | `sorry` | |
| bridge | a proof that fails; unused `sorry` (new) | |
| close_e2e, prelude | a fragment missing; a byte of tinyg.ndjson, PreludeX edited, wrong constant count | prelude_reexport: not run, needs leanexport |
| rv | `sorry`, a new axiom; False added, weakened conclusion (new) | |
| leanchecker, rv_leanchecker (part) | a "proof" of False that the kernel never saw (`#print axioms` calls it axiom-free); a theorem missing, or from another module | small package, same function `replay` |
| root (part) | `review_axioms.sh`: one axiom fewer in the pin; `sorry_scan.sh`: unused `sorry` in NanoLib | |
| arm (part) | the pin prints and compares its statements here, against an older build | the step itself, without a fault: S5, cold, on 0d29d356: 6 statements as pinned |
| x86 (part) | `image_check` on an empty image; `objdump_check` compares its counts (by reading) | |
| selfhost | R, A, M1, M2; a byte of B2 or GA_arm; a certificate edited | |
| fuzz_lean | R, script by script (11), A: 3 scripts run | |
| numrule | no Lean; an empty must-reject list; a checker that crashes on it; R, A (part: `accept.py` alone, on 2,560 texts of a run) | R, A reach only `accept.py`, the rest tests the rule built from the Lean source; M2: not its subject |
| stages | R, A; an expected stage changed; a program gone | M1, M2, N: not its subject |
| fuzz_qemu | R, A, M1, M2, M3 | |
| varshift | R, A, M3, no Lean | M1, M2: tests shifts only |
| fuzz_j | R, A, M1, M2 (new) | |
| own | R, A, N, no Lean | M1, M2: not its subject |
| fuzz_feat | R, M1 (28 mismatches), M2 (97), no Lean | A: hundreds of findings printed, but not finished in 25 min (it shrinks each one) |
| regress | R (14 of 19 scripts), A (15), M1, M2, N, no Lean; a test script in no step | M1, M2: only through byte comparisons, no script notices the wrong value; B1, not B2, is under test in neg_widths, owndiff |
| regress_slow | R (5 of 10 scripts; `feat_hand`, `check_armenc`: new), M2 (strictgaps, armfuzz, shim_stress) | R: `fuzz_arm` prints mismatches, but does not finish in 20 min (it shrinks each one); rvfuzz, rvsem test the committed translator, not the compiler |
| mathlib | R, M1, M2, no Lean; `sorry` in a lemma | |
| kernels | R, A, M1, M2, M3, no Lean; wrong expected output; no kernels | |
| cleanstop | R, A, C1; an empty program | M1, M2: no `%`, `^^^` in it |
| leanc | LeanC edited, source changed, no Lean | |
| terms | `-` means HAdd in the operator table (Nano/Base/OpTab.lean); its own self-test: 12,735 changes of meaning, all reported | R: it tests the reference front end, not the compiler |
| proofgen | done by TRIAL-EXPORT (`gate_faults.py`) | |

## 4. Weak spots that stay

* `nanogen.py` (fuzz_qemu, fuzz_j, terms): most programs ignore their input, so a wrong operator rarely shows. `arith` and `feat_fuzz` do not have this problem.
* `owndiff`: 18 of 200 verdicts differ from its Python model, which does not know the reruns of OWN_PASS.md; only its 15 fixed cases can fail. `own/pass.py` covers the rules.
* The faults were planted once each. A caught fault shows that the step can fail, not that it finds every fault of that kind.
