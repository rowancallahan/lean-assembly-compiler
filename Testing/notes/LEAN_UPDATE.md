# LEAN_UPDATE: what to rerun when the Lean version changes

nano says which programs are valid Lean and what they mean. For numbers, layout and names that is a description of one Lean version (now
4.35.0-rc3), checked by tests, not proved. Proofs that still compile say nothing about it. After changing `lean-toolchain`:

| what may have changed | rerun | passes if |
|---|---|---|
| when Lean makes a plain number a `Nat` (the number rule) | `Testing/nano/v2self/numrule/run.sh OUT SEED 5000`, two new seeds | `numrule: OK`; the planted mistakes are found |
| the same, on the border cases | `Testing/nano/v2self/strictgaps/run.sh` | 0 violations |
| which valid programs nano refuses | `numrule/refused.py` (its header says how) | read the diff of `refused.txt` |
| the term Lean makes of a program | `TERMS=full` step `terms` of `main_checks.sh`, with its self-test | 0 different |
| Lean's names (a def may not have one) | `Testing/nano/v2self/names/gen_names.sh check` | no difference |
| reserved words | `Testing/scripts/kwres_gen.py --check` | no difference |
| layout, precedence, `match` forms, comparisons | steps `fuzz_lean`, and `fuzz_feat` with `FEAT=1` | 0 FAIL |

A new wrong accept: add it to `Testing/nano/v2self/fuzz/feat_hand/base_gaps.txt` (must be refused) before changing the rule.
