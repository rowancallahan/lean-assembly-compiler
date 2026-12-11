# STATUS — where things are (first written 2026-12-04; state of green @ afd07e0a, 2026-12-10; docs pass keep_round1_fixdocs 2026-12-10)

Not re-verified in the docs pass: the "last full verification" column and the gate results are as recorded at afd07e0a.
Later on the integration line (keep_round1_integ2 @ 46e2b4b7): ARM build speed (ARM_SPEED.md) and the read-only review
(Testing/notes/review/, 17 notes; its doc findings are fixed in FIXDOCS.md, the rest is open).

Short and current. History: archive/FINAL_STATUS.md (integration log), archive/CHANGELOG.md, archive/SESSION_SUMMARY.md.
Rules and plan: ROADMAP.md. Trust: TRUST.md and Testing/TRUST.md. Index of design notes: DESIGN.md.

## What "nano" is
A strict subset of Lean 4 (toolchain 4.35.0-rc3), and C, its compiler written in that subset, which compiles itself
(B2 = B3 byte for byte). C is proved correct against Sail RISC-V (RV64) and DeepMind AArch64; the emitted program is
also given a meaning in con-leche's set-theoretic model of Lean (`Denotes`). A third, opt-in back end, native x86-64 on Kraken's model, has its own headline `nano_theorem_x86` (below). Sail ARMv9.4-A was removed from the main
line (owner, 2026-12-04; ARCHIVE.md); `Spec/ARM/Sail.lean` stays in Spec/, intentionally not built until the
Sail ARM definitions are updated.

## Headline theorems (statements unchanged in this phase)
| theorem | file | last full verification recorded |
|---|---|---|
| `Joint.nano_theorem` / `nano_correct` / `nano_close` (+ `_loaded`), `nano_correct_lean` | Main/Joint.lean, Main/JointLean.lean (side forms: Main/Side/Corollaries/Joint.lean) | green (archive/FINAL_STATUS.md "Green: verified"): build, standard 3 axioms, `leanchecker --fresh Joint`/`JointLean` exit 0; con-leche `--verified` accepted the export at f9ee5129 |
| `JointCloseDM.nano_theorem_dm` (+ `nano_correct_dm`, `joint_close_dm`) | Main/JointCloseDM.lean (Main/lakefile-arm.toml) | S5 runs, standard 3 axioms, leanchecker exit 0 |
| `JointCloseX86.nano_theorem_x86` (opt-in, `X86=1`) | Main/JointCloseX86.lean (Main/lakefile-x86.toml) | main_checks step `x86`: standard 3 axioms, `leanchecker --fresh JointCloseX86` exit 0 (X86_STATUS.md). Its machine is the PROPOSED Spec file Testing/x86/Spec/X86/Kraken.lean, pending owner review (TRUST_READ.md) |
| RISC-V + self-hosting: `C_correctLO`, `C_runsO`, `self_correct_C`, `Cert.sem_C`, … | Nano/Main/REVIEW.lean | `review_axioms.sh` = pinned (slot 6, ROOT=1) |

All headline axioms: `[propext, Classical.choice, Quot.sound]`, plus the Sail RV model's pinned opaque declarations on
the RISC-V theorems (Testing/scripts/review_axioms.txt).

## Gates (every merge)
`Testing/scripts/main_checks.sh`: (0) generated files as recorded (`generated.py --check`); (1) headline: `lake build Joint
JointLean` in Main/, axioms, `leanchecker --fresh`, NoCapIff, bridge `BridgeReal` + CloseE2E, `review_axioms.sh` + root
build (ROOT=1), JointCloseDM (ARM=1), JointCloseX86 + x86 self-host test (X86=1); (2) `selfhost_gate.sh`: regenerated Cert/SrcLink identical, RV fixpoint, native ARM
fixpoint, cross matrix, subset, code-size budget; (3) light fuzz (nano vs Lean, nano vs Sem on QEMU RV+ARM, J-level);
(4) front end: LeanC regenerates identically, `Nano.Expr.CLean`. One external run: `check_prelude.sh`
(Testing/TRUST.md "THE ONE CHECK").

## Branches of the consolidation phase (HISTORY: all of these are on green, see the next section)
| branch | what |
|---|---|
| keep_round1_final-green | the always-building line |
| keep_round1_simplify | SIMPLIFY_AUDIT.md + `natPin` split (DsM out of the Joint closure) + Joint.lean dedup |
| keep_round1_nocap | simplify + the `NoCap'` lemma + its bridge-lakefile fix |
| keep_round1_cruft | nocap + removal of Legacy/, BridgeLegacy, Testing/asm, genl ndjson (CRUFT_SWEEP.md) |
| keep_round1_gatefix | gate fixes (CONSOL-A) |
| keep_round1_notes | cruft + notes consolidation + CONSOLIDATION.md (docs only) |
| keep_round1_consol | green + gatefix + simplify + nocap + cruft + notes (CONSOL-A) |
| keep_round1_trim | consol + the owner-approved trims (CONSOLIDATION.md §3) + orientation READMEs |

## Since 2026-12-04 (all on green)
| change | note |
|---|---|
| numbered proof files merged by topic (96 → 19: NumP, OwnP, MainBridge, MainConv) | ARCHIVE.md (old part numbers); READMEs of Nano/{Parser,Ownership,SelfHost/Bridge} |
| x86-64 back end on Kraken, opt-in | X86_PLAN.md, X86_STATUS.md, Testing/x86/README.md, TRUST_READ.md (x86 section) |
| binary-operator table `Nano/Base/OpTab.lean`, `OpOk` | TABLES.md (Part 2, comparisons, scoped and stopped) |
| structure cleanups: `ObsRel`/`ObsMem`, `armDM_lift`, named result fields, `fldnorm`/`afetch` | STRUCTURE_2.md |
| basic heap freeing: `bsize e` / `bget e i` with a non-variable operand restore the heap top | SCALAR_FREE.md; FEATURE_BLOCKERS.md row 7 |
| alias investigation: not aliasing, out of work memory by design (classification (c)) | ALIAS_BUG.md |
| owner decisions (ROADMAP): backends RISC-V = Sail, ARM = DeepMind, x86-64 = Kraken; LANE; structure over size; build-speed rule (no optimising, check in at ~10% slower) | ROADMAP.md top |
| branch-only notes recorded | ARCHIVE.md "Branch-only work" |

## Size (keep_round1_trim; details CONSOLIDATION.md §3; recounted 2026-12-10 below)
189,327 Lean lines in 1,079 files (keep_round1_cruft: 322,596 in 1,286, plus the 593,443-line Sail ARM model, now off the
main line): handwritten proof 114,899, handwritten code 18,716, comments/blank/other 26,217, generated 17,922, tests
11,573. Required headline closures (Joint, JointLean, JointCloseDM, REVIEW): 843 modules, 168,496 lines.
Recount 2026-12-10 (green @ afd07e0a; `git ls-files '*.lean'`, kinds as in the READMEs' tables, generated = `generated.py` outputs under Nano/): 189,966 Lean lines in 1,047 files: code 20 files / 6,884, spec 31 / 4,523, proof 634 / 146,752, generated 195 / 18,916, test 167 / 12,891 (includes the x86 proofs and the proposed Spec file; the earlier buckets above used other rules, so compare only the total, which grew by 639 lines).

Recount 2026-12-10 (keep_round1_fixdocs; `git ls-files '*.lean'`): 190,155 Lean lines in 1,051 files; per-kind split not re-measured.

## Removed pieces
ARCHIVE.md: one row per removed piece, with the last commit that contains it (full sha) and a recovery command (owner: no git tags).

## Known open items
- `Chain434` lib in lakefile.toml lists an out-of-date module set (SIMPLIFY_AUDIT 2.5).
- Comments in hash-pinned files (Spec/, generator inputs such as Lex2/Par1/Own/Gen) still cite moved notes as
  `Testing/notes/X.md` (= `Testing/notes/archive/X.md`, DESIGN.md); elsewhere fixed (FIXDOCS.md lists what is left).
- Open review findings: Testing/notes/review/ (code-level items; the merge gate does not run `spec_check.sh`).
- G5's `OwnSpec.defOk` change not yet measured on the full corpus (Testing/TRUST.md).
- Nano still rejects some Lean-valid forms (e.g. `7 + (b <<< 3)`); the subset stays strict.
