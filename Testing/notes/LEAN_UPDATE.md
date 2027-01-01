# LEAN_UPDATE: what to rerun when the Lean version changes

nano says which programs are valid Lean and what they mean. For numbers, layout, comments and names that is a description of one Lean version (now
4.37.0), checked by tests, not proved. Proofs that still compile say nothing about it. After changing `lean-toolchain`:

| what may have changed | rerun | passes if |
|---|---|---|
| when Lean makes a plain number a `Nat` (the number rule) | `Testing/nano/v2self/numrule/run.sh OUT SEED 5000`, two new seeds | `numrule: OK`; the planted mistakes are found |
| the same, on the border cases | `Testing/nano/v2self/strictgaps/run.sh` | 0 violations |
| which valid programs nano refuses | `numrule/refused.py` (its header says how) | read the diff of `refused.txt` |
| the term Lean makes of a program | `TERMS=full` step `terms` of `main_checks.sh`, with its self-test | 0 different |
| Lean's names (a def may not have one) | `Testing/nano/v2self/names/gen_names.sh check` | no difference |
| reserved words | the words of `Lean.Parser.getTokenTable` of both versions, and `Testing/nano/attack/brute_names.py` (branch keep_round1_attack, about 25 min): `kwres_gen.py --check` compares only our own files and sees no change of Lean | no new word |
| where a comment begins and ends | `Testing/nano/v2self/fuzz/doc_probe.py CHECK DIR`, once with `4` as the last argument (6 min) | 0 WRONG |
| everything at once: the same programs in both versions, accepted or not and the values | `Testing/nano/v2self/leandiff/two.py OLD NEW DIR FILES` on the examples, probes and the texts of step `numrule` (`WORKDIR/numrule/terms`) | read every difference; add a pair to `leandiff/pairs.txt` |
| which version nano reads | `Testing/scripts/lean_version.py` (step `generated`) | 0 differ |
| the parser | `diff` of `src/lean/Lean/Parser/{Basic,Term,Command,Extension}.lean` between the two toolchains | read it |
| layout, precedence, `match` forms, comparisons | steps `fuzz_lean`, and `fuzz_feat` with `FEAT=1` | 0 FAIL |

**What 4.35.0-rc3 to 4.37.0 changed for nano** (2027-01-01; every proof still compiled):
* The text of a doc comment begins directly after `/--`. 4.35 skipped comments there first. `/-- -- -/ def k .. := a + 65 /- /-` and on the next line ` -/ def k .. := a + 66 -- -/`: `k` is
  `a + 66` in 4.35 and `a + 65` in 4.37, with no error in either. nano followed 4.35, so it was a **wrong value** under 4.37. Found by step `fuzz_lean`.
* New words: `throws` (as a parameter), `declare_decidable_int_quantifiers`, `declare_decidable_uint_quantifiers`.
* New root names (the table of `gen_names.sh`), among them `mixHash32` and `getObjTagNat`.

All differences between the two versions that nano can meet: `LEAN_437_PARSER.md`.

A new wrong accept: add it to `Testing/nano/v2self/fuzz/feat_hand/base_gaps.txt` (must be refused) before changing the rule.
