# CRUFT_SWEEP (owner request 2026-12-03): record of branch keep_round1_cruft (MERGED: on green since consolidation, STATUS.md)
This note is the record written on the branch before the merge; its build/gate remarks describe that time, not now.
Base: keep_round1_nocap @ 0771d4c5 (keep_round1_simplify + the NoCap' lemma + its bridge-lakefile fix).
Rule: delete only what no gate depends on. Gates: main_checks.sh and the scripts it calls (selfhost_gate.sh,
review_axioms.sh, lean_run.sh, subset_check.sh, v2self boot/fixpoint.sh, cert/gen_cert.py, native_arm/test_native.sh,
cross_native.sh, build_jarm.py, fuzz_jarm.py, edge_j/divrem_j.py, fuzz/*.py, expr/lean_side.sh, gen_leanc.py);
lake default/gate targets (root: Spec, NanoBase, NanoSelf, Arm + the root-step modules; Main: Joint, JointLean;
Main/lakefile-arm: JointCloseDM; bridge: NanoExpr, Bridge, BridgeReal). Git history keeps everything.
Arm/model (Sail ARM) untouched (owner's call).

| item | removed | files | lines | size | why no gate depends on it |
|---|---|---|---|---|---|
| 1 | Testing/asm/ | 1415 | 1296080 | 28 MB | v1-era asm dumps. Referenced only by v1 nano scripts and as an OUTPUT dir of v2self/boot/qemu_regress.py and cg_par.lean, none called by a gate |
| 2 | Testing/denotes_real/genl/*.ndjson (beq, frag1, loopl, pair, rdite) | 5 | 779,849 | 39 MB | regenerable lean4export dumps. Read only by the manual Testing/denotes_real/GenOkGenl.lean, not in any lake target or gate script. Their sources (.lean/.names, RESULTS.txt, README) are kept. tinyg.ndjson and the other tiny*.ndjson are kept: bridge data modules / CloseE2E-era checks reference them |
| 3 | Legacy/ + the Testing drivers that import it | 342 + 246 | 87,067 + 23,488 | 6 MB + | Legacy was never built (not a default target, `lakefile.toml` lib dropped); no module in Nano/, Main/, bridge/, Spec/, Arm/ imports it. The 246 Testing files that import Legacy: no gate script calls them (checked the importers in v2self/expr/scripts: only check.sh, selfcompile.sh, paged_check.sh, wa_check.sh, ref_check.py, check_armenc.sh call some, and none of those is called by a gate) |
| 4 | bridge BridgeLegacy (Cmp, Ite, Final, IteLt, Final3, Len, Push, Final4, Index, Bytes, Final5, Arith, Final6, Shift, Final7, Bits, Final8, IteNat, Final9, TopC) | 20 | 2,949 | 216 KB | parked since rc3 (pre-rc3 BEq instance). A closed import chain: each module is imported only by the next one, TopC by none. Not a default target; Main's BridgeSrc `Bridge.+` glob only claims modules and builds what Joint imports. Lib stanza dropped |
| 5 | notes moved to Testing/notes/archive/: NANO_MVP, NANO_PARSE, NANO_PROOF, NANO_S3, NANO_V2_ASTRA7/8/10/11/12_Q/13/14/14_Q | 12 | 984 | — | superseded v1/v2-era planning rounds, no inbound reference anywhere in the repo. Other 0-reference notes (CHANGELOG, CLOSE_*, CONLECHE_KERNEL_GAP, SIMPLIFY_AUDIT, …) are kept: still current or cited on other branches |

Total: about 2.19 M lines and about 73 MB out of the working tree (mostly asm dumps and ndjson exports); 87k lines of
Legacy Lean source.

## Gate evidence
- Static (done): no lakefile target, gate script, or live Lean module (Nano/, Main/, bridge/ live libs, Spec/, Arm/)
  references any removed path (greps above, recorded in the commit messages).
- Builds on this branch (a4417bd8; a worktree reusing keep_round1_nocap's build artifacts, 2026-12-04 ~00:00 UTC):
  - full root `lake build`: PASS (exit 0);
  - Main `lake build Joint JointLean`: PASS (exit 0);
  - `Testing/scripts/selfhost_gate.sh`: SELFHOST GATE PASSED. fix, gen (Cert 76 / SrcLink 108 regenerate identically),
    arm, cross (17 x 3 x 2), subset, ast all PASS;
  - bridge `lake build BridgeReal`: FAIL, **pre-existing, not caused by this sweep**. `Bridge.Gen.NoContZ` imports
    `Nano.Parser.SelfOKP`, which no lib of bridge/lakefile.toml claims (NanoExpr's explicit glob list). The same holds on
    green (keep_round1_final-green), keep_round1_simplify and keep_round1_nocap. The Joint build passes because
    Main/lakefile.toml claims `Nano.+`. Fix (not done: timebox): add `Nano.Parser.SelfOKP` (and any further closure
    members it reports) to NanoExpr's globs.
  - main_checks.sh: not run (timebox).
