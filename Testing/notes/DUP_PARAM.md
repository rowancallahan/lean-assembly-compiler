# DUP_PARAM: same proof with one parameter swapped; target back-end duplicates

Branch `keep_round1_dupparam`, from `keep_round1_final-green` @ 4d632733. Scope: FIXDEAD.md "Left, and why" rows
`qE_step … q_all`, `gen_main`/`gen_mainN`; run-targets.md 1.17, 3.1 to 3.4, 3.11. No Spec/ file, model, generated file
or headline statement was edited. No `sorry`, no new axiom.

## Numbers

| | before | after |
|---|--:|--:|
| tracked `.lean` files | 1,028 | 1,029 |
| tracked `.lean` lines | 188,692 | 188,600 (−92) |
| `git diff --shortstat` (code commit) | | 28 files, +411 / −503 |
| x86 closure, cold: `lake -f lakefile-x86.toml … build X86K JointCloseX86`, 4 cores / 15 GB | 13m44s wall, 44m38s user, 1094 jobs | not re-measured cold; 1095 jobs (one new module) |
| warnings in that build log | 123 | 123 |

Build time: no measurable effect expected (one small new module, ~90 lines fewer); I did not run a second cold build.

## 1. Parameter families

| family | what was done |
|---|---|
| `OwnWF.qE_step … q_all` (`NdAr`) and `Templates.qE_step … q_all` (`PAr`, DBPar.lean) | The true pair: the same 9 lemmas for two node predicates. New in `ParInduct.lean`: `NdCl P` (one field per `Nd` constructor the parser builds), `nd_all`, `pExpr_nd`. `OwnWF.ndAr_cl` and `Templates.par_cl` are the instances (10 lines each); both `Q*` blocks, `ql_iff`, `ar_dropInp`, `ar_mkPairFlat`, `mkPairFlat_par` are deleted. `dropInp_mem` (two copies) is now `ParSpec.dropInp_mem`. |
| `ParSerLen.qE_step … q_all` | Not changed. FIXDEAD paired it with OwnWF, but only the lemma headers and the `refine pX_step {…}` lines agree; the clause bodies are arithmetic on `Nd.ser` lengths and the motives of `pLoop`, `pCallDef`, `pArgs` have other shapes. The generic lemma for it already exists (`pExpr_step …`, `p_fuel_le`). Same for `SelfOKP.sE_step … s_all`, `MainTyP.pE_step … p_all`. |
| `gen_main` / `gen_mainN` | The proof was not duplicated (`gen_mainN` calls `gen_main`); the 20-line conclusion was. It is now `Templates.MainRuns C pr T p s0 x` (GenMain.lean), used by both statements. Users (`HostOk`, `HostOom`) build unchanged. |
| `renN_ite` (3 copies), `renN_prod`, `renN_casesOn` (2 copies), bridge | The generic `renN_head` existed in `Gen/AnnRen.lean` with 2 users. Moved next to `renN` (`Close/Rename.lean`); the five hand-proved copies are now `renN_head h (by decide)`. Names kept. May conflict textually with the bridge exact-duplicate session if it deletes one of the copies: take either side. |
| `ObsMem.store8` / `store1` (ARM) and x86 `rel_store8` / `rel_store1` | See 2. |

## 2. Target back ends

New file `Nano/Run/PermTarget.lean` (namespace `JT`, imports `HostOn` only; no instruction set):

| moved / new | from | users |
|---|---|---|
| `FetchX`, `Keep`, `GoesK`, `jumpTo`, `InBlocks` | `A64Sem.lean` | A64Sem, A64SemN, X86Sem |
| `PermLoader` (was `ArmLoader`; renamed everywhere, no alias) | `A64Sem.lean` | the three targets, Nano/Main ARM tops, `Arm/apc/Blocks/ArmDMTop`, `X86K.XTop` |
| `DataK`, `PermOK`, `perm_keep` | `ArmTarget.lean` | the three targets |
| `perm_m0_obs`, `perm_inv_init` (new) | bodies copied 3 times: `armLaws`, `natLaws`, `xLaws` | each `m0_obs` / `inv_init` field is now one line |
| `ObsMem.store8_mem`, `ObsMem.store1_mem` (new, generic in the new observation) | `ArmTarget.ObsMem.store8/1` and the case analysis inlined in x86 `rel_store8/1` | ARM's `ObsMem.store8/1` are one-line instances; x86's two lemmas lost their memory part (about 40 lines) |
| `cbyte_sbm`, `toUInt64_inj8`, `toNat_ofNat_lt`, `ofInt_toNat'`, `wr_zero`, `ea_wrap` | `ArmTarget.lean` | ARM blocks, `X86K.XStep`, `X86K.XTarget` |

`X86K.XTarget` imports `Nano.Run.PermTarget` instead of `Nano.Run.ArmTarget`; `X86K.XSem` imports it instead of
`Nano.Run.A64Sem`. The x86 closure still contains the ARM files, through `XImg` (`NatEnc`, `JNorm`), `XTrans`
(`JArmInst`, `JArmCand`) and `XTop` (`NativeNano`): see the list below.

## Needs design (not done)

| item | why |
|---|---|
| (DONE later, Testing/notes/STRUCT_JBITS.md) run-targets 3.4: J dispatch written twice (`StepLaws.step_ok`, x86 `stepX`) | `StepAt` / `StepLaws` are tied to `JTarget.Rel`. A relation-generic `StepLaws` changes the type of `JTarget.Laws.steps` (RV, rv2arm, GUniform). For x86 it would save the 3-line `cases` skeleton only: the per-kind arms of `stepX` are x86 lemmas with their own side conditions. |
| (DONE later, STRUCT_JBITS.md) run-targets 3.11: `jArmBits.l2_*` used by x86 | The L2 facts are about `encG`, not ARM, but their proof (`JArmBitsL2`) imports `JArmView` → `ArmEncOK` → `ArmTarget`, `ArmRA3` and uses `ArmRA.o0_eq … u64`, `ArmRA.encG_lt`. A `JViewBits` structure alone renames, it removes nothing from the x86 closure. Needs: the bit lemmas of `ArmRA*` in a neutral file first (crosscut.md `Nano/Base/U64.lean`). |
| (DONE later, STRUCT_JBITS.md) x86 imports `NatEnc` (`jk`, `jA`, …), `JNorm` (`JOK`, `norm`), `NativeNano` | Same: neutral definitions in ARM-route files (`NatEnc` imports `NatImgLaws`; `JNorm` imports `ArmRA`). A file split with many importers. |
| run-targets 3.5: `JTarget.Rel` / `GTarget.Rel` / `Mid` / `NMid` field lists | `extends ObsRel` changes anonymous-constructor uses in every target (x86 builds `Rel` by `⟨c, ?_, …⟩` in 5 lemmas). |
| `armLaws` / `natLaws`: `reg_map`, `kept_map` (same 5 lines, `A64Sem` vs `A64SemN`) | A shared lemma needs the two 8-conjunct statements written out: no lines saved. |
| `NdCG.inv_ite` / `invT_ite`, `inv_site` / `invT_site` (value mode `CG` vs tail mode `CT`) | Two inductive types; one proof needs `CG` and `CT` as one family with a mode index. |
| `Bridge.Close.splitDots_nodot`, `splitDots_one` (LoopNoC.lean) = `GenNorm.splitDots_nodot`, `Gen.splitDots_app` with the hypothesis as `∀ ch ∈ cs, ch ≠ '.'` | The two general ones should sit next to `splitDots` (`Real/Tr.lean`); LoopNoC does not import either today. Left to the bridge duplicate session. |
| `ParSerLen`, `SelfOKP`: `(hB f (Nat.le_refl f))` on every step | They state steps in the `∀ g ≤ f` form and use only `g = f`. Switching to `p_induct` removes 8 `refine` lines per file and the `Q*` names; a rewrite of two proofs, no generic lemma. |

## For the docs session

`ArmLoader` is now `PermLoader`: `Testing/notes/ROADMAP.md:684,755` and `FIXDOCS.md:115` still say `ArmLoader` (history;
not edited). `Nano/Run/Target.lean:33` says the store frame lemmas are "in ArmTarget" (now PermTarget).
`Testing/notes/review/run-targets.md` rows 1.17, 3.1, 3.2, 3.3 are done by this branch.

## Verification

Container: 4 cores / 15 GB, Lean 4.35.0-rc3, con-leche 3b37939f, Kraken 120924f9, DeepMind code-verification b0f729a.
`X86=1 ARM=1 ARM_JOBS=2 Testing/scripts/main_checks.sh` at 7b3d0a1 (the code commit): no FAIL, 68m35s wall.

| step | result |
|---|---|
| generated | PASS: 222 inputs/outputs as recorded |
| spec | PASS: Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS: 8 finals on `[propext, Classical.choice, Quot.sound]` |
| leanchecker | PASS: `--fresh Joint`, `JointLean` |
| nocap, bridge (`lake build BridgeReal`), close_e2e (16/16), prelude | PASS |
| arm | PASS: JointCloseDM + ApcSrc + BlocksSrc build; `nano_theorem_dm` on the 3 standard axioms; `leanchecker --fresh JointCloseDM` exit 0 (1874 s) |
| x86 | PASS: X86K + JointCloseX86 build; `nano_theorem_x86` on the 3 standard axioms; leanchecker; objdump check, M1 native, test_jx86, image_check 28397 instructions, 0 mismatches |
| selfhost | PASS: SELFHOST GATE PASSED |
| fuzz_lean, fuzz_qemu, fuzz_j, leanc | PASS |
| prelude_reexport | SKIP: no `leanexport` here |
| rv, root, mathlib | SKIP: `../deps/sail-riscv-lean-435` is not on this machine |
| nk_lean | SKIP: not in this tree |

NOT verified here: `ROOT=1` (root package build, `nano_theorem_rv` and its pinned axiom list, `review_axioms.sh`, NanoLib).
What this branch changes for it: only Nano files, which the root globs also build. Every file that mentions a moved
or renamed name (`ArmLoader`, `PermOK`, `DataK`, `GoesK`, `FetchX`, `ea_wrap`, `wr_zero`, `cbyte_sbm`, `dropInp_mem`,
`q_all`, `gen_main`, `renN_head`) was compiled in the Main closure by the x86 and ARM builds above (checked: each has
an `.olean` under `Main/.lake`), so no Sail-only file uses them. S5 / slot 6 should run `ROOT=1 Testing/scripts/main_checks.sh`.
