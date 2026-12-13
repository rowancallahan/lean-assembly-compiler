# FIXDEAD: dead code, build noise, exact duplicates

Branch `keep_round1_fixdead`, from `keep_round1_reviews` @ 85425ee1. Source of the candidates: `Testing/notes/review/*.md`.
Every deletion was checked by `git grep -w` over the whole repo (Lean, scripts, lakefiles, generators) and then by a build.
No Spec/ file, vendor model, generated file or headline statement was edited. No comment was changed except where a tool
rewrote a deleted lemma name (one line, `Close/FullLpSelf.lean`).

## Numbers

| | before | after |
|---|--:|--:|
| tracked `.lean` files | 1,051 | 1,025 |
| tracked `.lean` lines | 190,152 | 188,496 (−1,656) |
| `git diff --shortstat` (all files) | | 114 files, +99 / −1,763 |
| `#print axioms` in library modules (outside REVIEW / Tests / Main) | 99 | 8 |
| `cd Main && lake build Joint JointLean`, cold (con-leche clone + build included), 4 cores / 15 GB, same host | 15m43s wall, 50m23s user (976 jobs) | 16m17s wall, 51m14s user (958 jobs) |
| warnings in that build log | 5,231 | 5,211 |

## 1. Deleted (dead)

| what | note |
|---|---|
| `Nano/Expr/{RvExpr,CExprTop,EntryC,CLeanExpr,CNat}.lean` | no declaration, no importer |
| `Nano/Run/Loop.lean` | only `upd2` was used; it is now `CallProbe.upd_upd` in `Run/Call.lean` (see 3) |
| `Templates.PV`, `EV`, `EVw`; `HeapEV.Fin1`; `Rel.relP_of` | no user |
| Lexer: `bv1`, `bv0`, `bv_ite`, `bv_nat`, `bv_f`, `bv_t`, `len_eq` | no user |
| `bridge/Close`: `thmOk_close`, `thmOk_parts`, `eq_ne_self`, `wfk_N`, `allSuf_cons`, `df_single`, `cnsts_spine`, `ProgCkN'`; `FullTy.lean` (empty) | no user |
| `bridge/Gen/Check.lean`: `GenOkC`, `GenOkS`, `GenOkP`, `genTab`, `genTabL`, `genThms`; `Gen/Infer.lean`: `inferX`, `boolX` | no user. Landed in commit 76398da, not in the commit whose message names them (c. "bridge/Gen: delete dead defs" holds only `Infer.lean`) |
| `bridge/{Typed,Check,EvSkeleton}.lean` (683 lines) | `Fa2` moved to `Gen/InferN/Call.lean` (same name `Bridge.Skel.Fa2`); `Check.spine_eq` users now use the existing copy `GenNorm.spine_eq'` |
| `bridge/Real/{NanoC,NanoCDen,NanoN,NanoNDen,NanoLet,NanoLetDen,NanoS,NanoSDen,NanoFDen,NanoP}.lean` | demo leaves; their imports in `GenMain.lean`, `Gen/Check.lean` removed |
| `Arm/apc/Blocks/{Axioms,AxiomsDMN,AxiomsDMNTop,AxiomsDMETop,AxiomsDMNanoTop}.lean` | nothing imports them; 68 `#print axioms`. NOT built here (see Verification) |
| `lakefile.toml` lib `Chain434` | hand-listed 4.34 root set, out of date (STATUS.md:66) |
| scripts `reorg_move.py`, `chain434_roots.py`, `axioms434.lean`, `stages/` | moved to `Testing/scripts/archive/`, not deleted. `sorry_scan.sh` no longer adds `Chain434` |

## 2. `#print axioms` removed

23 lines: `bridge/Close/{LoopNoC,LoopNoCEmit,LoopNsc,FullLpMain}` (13), `SelfHost/Bridge/{MainSelfGuard,SemXSelf}` (5),
`OwnSelf`, `SelfOKP`, `SemSelf` (2), `SemStable`. Plus the 68 in the five deleted Arm files.

## 3. Exact duplicates unified

Rule: keep the copy every other copy already imports; delete the rest; rewrite users to the kept full name.

* `Gen/ShapeB.lean`: its own `shapeB`, `loopHeadB` deleted; it now imports `Close.Gen` and uses `Close.shapeB` (the copy
  the check `ProgCk` runs). `Close/Gen.lean` itself is unchanged.
* `GenNorm.sc_mono` (= `Engine.sc_mono`).
* `ParRunObl.isTyF` (= `Frame.isTy`, which moved from `ParRunWF.lean` to `ParRun.lean`, next to `Frame`).
* `upd2` / `Expr.upd_upd`: one `CallProbe.upd_upd` in `Run/Call.lean`.
* bridge (9): `Close.trS_p`, `emitXs_loop_selfOk'` (and the then-empty `Close/LoopParser.lean`), `hdef_emitXs`,
  `lpPartsC_full`, `RenProg.shOf_shTy`, `RenProg.resNames_res`, `ProgCkFacts.{trName_nano,fragPre_nano,fragPre_lookup_nano}`.
* Nano (13): `bIuN`, `toU_toNat_lt`, `bsize_tU`, `ParInv.flat2_len`, `nd_ser_pos`, `serL_len`, `u_sub'`,
  `len_le_flatMap`, `NumP.tag1`, `w2_eq2`, `w2_or`, `v85_drop`, `v8_drop`, `MainConvX.stF_none`.

## Left, and why

| item | why |
|---|---|
| `OwnSpec.Linear` | unused, but it is the name the file header and `Own.lean` give the discipline: owner's wording |
| `NanoMain.BndP` vs `OwnWF.Bnd` | `BndP` is in `Nano/Main/Sem.lean` (`OwnStage`), a statement-level definition |
| `Gen/Prog.lean` tail (`Aux`, `Norm`, `liftId`, `genProg`, `lamFree`) | `Prog.lean` is a spec (trusted-read) file |
| `Real/LamDemo`, `LamRegime` | kept as leaves: `Testing/denotes_real/selfcheck.sh` names `LamDemo.lam_regime_g` (that script is itself stale: `Bridge.Main` does not exist) |
| `LaySpec.l10_sound` | top result of `LaySound*`; lexer.md 4.1 is a design question, not dead code |
| `Arm/apc/Blocks/AxiomsDM.lean`, `AxiomsDMRelease.lean` (8 prints) | cited as the build targets that show the axioms (`Spec/ARM/README.md`, `Nano/Run/README.md`, `ArmDMRelease.lean`) |
| `#print axioms` in `Main/JointCloseDM.lean` (3), `JointCloseX86.lean` (1), `Nano/Main/REVIEW.lean`, `Tests/SelfInWitness` | headline files / the x86 gate greps the build log / `review_axioms.sh` |
| duplicates with 30+ use sites: `ParInv.bget_bset'` (402), private `tN`/`tU` (51), `NumP.ueq` (44), `aR_lt` (31) | churn larger than the gain (since unified: `DUP_NANO.md`) |
| duplicates where no copy imports the other (about 40 groups in `dups.py` output: `u_add`/`uadd`, `u_lt'`/`ult`, `andm`, private `*_inj`, `renX_*`, `sc_trS`, `shOfE_trS`, `itRK_it`, ...) | need a new shared file (crosscut.md: `Nano/Base/U64.lean`): a design step (the Nano/ ones since unified: `DUP_NANO.md`) |
| `qE_step … q_all` (OwnWF / ParSerLen), `gen_main`/`gen_mainN` | same text, different `Q*`; marked needs-design in the review |
| duplicates with a copy in `Arm/apc`, `Testing/x86/X86K`, `Main/SelfC`, `Expr/SelfSrc`, Sail-only files | not buildable or too heavy to iterate on in this container |
| unused hypotheses (`cases_step`, `finCap_of`, ...), linter options, dead imports | not in this task |

## For the docs session (comments now stale; not touched here)

`Nano/Expr/Entry.lean:5`, `MachExpr.lean:6`, `CExpr.lean:4,6`, `CData.lean:389` (generated: `Testing/nano/expr/gen_cdata.lean:21`)
name the deleted shells. `Run/Templates.lean` header (`PV`), `HeapEV.lean:3`, `EVSFin.lean:1` (`Fin1`). `bridge/Gen/Check.lean`
header and `Gen/README.md:9` (`GenOkC`); `Gen/Infer.lean` header (`inferX`); `Gen/ShapeB.lean:2` ("copied verbatim here").
`Nano/Base/OpTab.lean:6` and `TABLES.md:17,44,62,137,156,179` (`Bridge.Typed`). `Arm/apc/Blocks/NOTES.md:3-4,92`,
`Arm/apc/README.md:9` (`Blocks.Axioms`). `TRUST_READ.md:628` line count of `Gen/Check.lean`. `STATUS.md:66` (Chain434).
`bridge/README.md`, `Testing/denotes_real/TinyLam.lean:1`.

## Verification

Build time: no gain (after is 34 s slower in wall time, 51 s in user time: one run each, so this is within what I can
call noise, but it is not faster). The deleted files were small leaves; `Gen/ShapeB` and `Close/Orig` each gained one
import of a module that was already in the closure.

Container: 4 cores / 15 GB, Lean 4.35.0-rc3, `../deps/sail-riscv-lean-435` @ dc3e7a5e, con-leche 3b37939f.

| step | result |
|---|---|
| `cd Main && lake build Joint JointLean` | exit 0 |
| `cd bridge && lake build BridgeReal` | exit 0 (793 jobs) |
| root `lake build` (default targets) + `Nano.Expr.CLean`, `Tests.{SelfInQuiet,SelfInPath,AuditSpace,SelfInWitness}` | exit 0 |
| `python3 Testing/scripts/generated.py --check` | 222 inputs/outputs as recorded (no compiler-source or generated file changed, so no regeneration was needed) |
| `ROOT=1 Testing/scripts/main_checks.sh` at b9eb40c | no FAIL, 34 min |

`main_checks.sh` lines: PASS generated, joint (8 finals on `[propext, Classical.choice, Quot.sound]`), leanchecker
(`--fresh Joint`, `JointLean`), nocap, bridge, close_e2e (16/16), root (8 REVIEW theorems, axioms as pinned), selfhost
(SELFHOST GATE PASSED: fixpoints, cross matrix, subset, ast), fuzz_lean, fuzz_qemu, fuzz_j, mathlib, leanc.
SKIP arm, x86, nk_lean.

NOT verified: `ARM=1` and `X86=1` (no DeepMind / Kraken model here, and the ARM closure does not fit this container's
memory: the root build at 3 parallel jobs was killed once; it passes at 2, with `SelfSrc` and `Cert.Defs54` alone).
What this branch changes for those two: five deleted `Arm/apc/Blocks/Axioms*.lean` files that nothing imports, and Nano
files they import. A grep for every removed name over `Arm/`, `Testing/x86/`, `Main/` finds no use. S5 should run `ARM=1`.

The gate needs the root package built first on a 15 GB machine:
`LEAN_NUM_THREADS=2 lake build`, after building `Nano.SelfHost.Cert.Defs54` and `Nano.Expr.SelfSrc` each alone.
