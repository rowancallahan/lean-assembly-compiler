# STATUS — where things are (2026-12-04, consolidation phase)

Short and current. History: archive/FINAL_STATUS.md (integration log), archive/CHANGELOG.md, archive/SESSION_SUMMARY.md.
Rules and plan: ROADMAP.md. Trust: TRUST.md and Testing/TRUST.md. Index of design notes: DESIGN.md.

## What "nano" is
A strict subset of Lean 4 (toolchain 4.35.0-rc3), and C, its compiler written in that subset, which compiles itself
(B2 = B3 byte for byte). C is proved correct against Sail RISC-V (RV64) and DeepMind AArch64; the emitted program is
also given a meaning in con-leche's set-theoretic model of Lean (`Denotes`). Sail ARMv9.4-A is frozen (TRUST.md).

## Headline theorems (statements unchanged in this phase)
| theorem | file | last full verification recorded |
|---|---|---|
| `Joint.nano_theorem` / `nano_correct` / `nano_close` (+ `_loaded`), `nano_correct_lean` | Main/Joint.lean, Main/JointLean.lean | green (archive/FINAL_STATUS.md "Green: verified"): build, standard 3 axioms, `leanchecker --fresh Joint`/`JointLean` exit 0; con-leche `--verified` accepted the export at f9ee5129 |
| `JointCloseDM.nano_theorem_dm` (+ `nano_correct_dm`, `joint_close_dm`) | Main/JointCloseDM.lean (Main/lakefile-arm.toml) | S5 runs, standard 3 axioms, leanchecker exit 0 |
| RISC-V + self-hosting: `C_correctLO`, `C_runsO`, `self_correct_C`, `Cert.sem_C`, … | Nano/Main/REVIEW.lean | `review_axioms.sh` = pinned (slot 6, ROOT=1) |
| `JointCloseSail.*` | Main/JointCloseSail.lean | frozen; gated only at keep_round1_backend-divxor @ 051035f0 |

All headline axioms: `[propext, Classical.choice, Quot.sound]`, plus the Sail RV model's pinned opaque declarations on
the RISC-V theorems (Testing/scripts/review_axioms.txt).

## Gates (every merge)
`Testing/scripts/main_checks.sh`: (1) headline: `lake build Joint JointLean` in Main/, axioms, `leanchecker --fresh`,
`review_axioms.sh` (ROOT=1), JointCloseDM (ARM=1); (2) `selfhost_gate.sh`: regenerated Cert/SrcLink identical, RV fixpoint,
native ARM fixpoint, cross matrix, subset, code-size budget; (3) light fuzz (nano vs Lean, nano vs Sem on QEMU RV+ARM,
J-level); (4) front end: LeanC regenerates identically, `Nano.Expr.CLean`. One external run: `check_prelude.sh`
(Testing/TRUST.md "THE ONE CHECK").

## Branches of the consolidation phase (none merged to green yet unless stated by the coordinator)
| branch | what |
|---|---|
| keep_round1_final-green | the always-building line |
| keep_round1_simplify | SIMPLIFY_AUDIT.md + `natPin` split (DsM out of the Joint closure) + Joint.lean dedup |
| keep_round1_nocap | simplify + the `NoCap'` lemma + its bridge-lakefile fix |
| keep_round1_cruft | nocap + removal of Legacy/, BridgeLegacy, Testing/asm, genl ndjson (CRUFT_SWEEP.md) |
| keep_round1_gatefix | gate fixes (CONSOL-A) |
| keep_round1_notes | cruft + this notes consolidation + CONSOLIDATION.md (docs only) |

## Size (keep_round1_cruft @ 8726251; details CONSOLIDATION.md §1)
322,596 Lean lines in 1,286 files outside Arm/model (593,443, frozen, not counted). The four required headline
closures (Joint, JointLean, JointCloseDM, REVIEW) together: 906 modules, 186,149 lines. 83,183 lines are one generated
demo data file (bridge/Bridge/Real/Data/DsM.lean) outside every headline closure.

## Known open items
- bridge `lake build BridgeReal` fails: `Bridge.Gen.NoContZ` imports `Nano.Parser.SelfOKP`, not claimed by bridge
  NanoExpr's globs (pre-existing; CRUFT_SWEEP.md).
- `statement_check.sh` (compiler-#1 `Proven.*` fingerprints) is marked LEGACY-ERA and still names `Legacy.*` modules,
  removed by the cruft sweep; it cannot run as is. Whether those 69 statements stay pinned is the owner's call
  (CONSOLIDATION.md §2, item P6).
- `Chain434` lib in lakefile.toml lists an out-of-date module set (SIMPLIFY_AUDIT 2.5).
- G5's `OwnSpec.defOk` change not yet measured on the full corpus (Testing/TRUST.md).
- Nano still rejects some Lean-valid forms (e.g. `7 + (b <<< 3)`); the subset stays strict.
