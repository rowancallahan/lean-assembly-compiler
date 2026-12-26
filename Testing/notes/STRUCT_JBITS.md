# STRUCT_JBITS: the J-bit view in neutral files; one J dispatch for every target relation

Branch `keep_round1_jbits`, from `keep_round1_final-green` @ 52b8f82f. Scope: DUP_PARAM.md "needs design" rows for
run-targets 3.11 and 3.4 (Testing/notes/review/run-targets.md). No Spec/ file, model, generated file, compiler-source
file or headline statement was edited. No `sorry`, no new axiom.

## 1. The J-bit view has a neutral home

| new / changed file | content | came from |
|---|---|---|
| `Nano/Run/JBits.lean` (new, namespace `JBits`) | bit toolkit (`u64`, `orA`, `orB`, masks, tactics `wnorm` / `orsum` / `rsum`); Gen's words as sums (`g1_sum` … `g5_sum`, `addi_V`, `I_V`, `S_V`, `sh_V`, `B_V`, `jal_V`); `B_fields`, `J_fields`; `encG_lt`; the accessor layer `C.e1` … `C.e13` on a word (`x1` … `x13`, `xC`, `x8_br`, `and3_e`); `alu_bits`; `le4`, `word_back`, `flat_len` | `ArmRA.lean` (31 declarations, and the proofs of its 13 field lemmas), `ArmRA2.lean` (`and3_iu`), `ArmRA3.lean` (6), `JArmBitsL2.lean` (`xC`, `x13`, `and3_e`) |
| `Nano/Run/JView.lean` (new, namespace `JT`) | `jk`, `jA`, `jB`, `jC`, `jop`; `JViewBits` (the 8 `l2_*` facts) and its proof `jViewBits` | `NatEnc.lean` (the 5 functions), `JArmView.lean` (the 8 fields), `JArmBitsL2.lean` (the proof; file deleted) |
| `Nano/Run/GenWords.lean` (was `JArmGen.lean`) | `g42_e70`, `e70_len`, + `g40_le4`, `g40_ne`, `g40_first`, `e72_all` | `ArmEncOK.lean`, `Main/NativeNano.lean` |
| `Nano/Run/JNorm.lean`, `CjUnique.lean` | unchanged content; import `JBits` / `GenWords` instead of `ArmRA` / `ArmEncOK` | |
| `Nano/Run/JArmView.lean` | `structure JArmBits extends JViewBits` (the `l4_*` fields stay); `jArmBits.l2_*` still works | |
| `Nano/Run/ArmRA.lean` | RA's field lemmas `o0_eq` … `o8_eq`, `u4_eq` … `u6_eq`, `br_o7` keep their statements; each is now one line (`JBits.x…`): RA's extractors have the bodies of `C.e1` … `C.e12` | |

Renamed where used: `ArmRA.u64 / le4 / orA / encG_lt / …` are `JBits.…` (35 names). `alu_facts` (ARM, 7
conjuncts) stays; the three neutral users take the new `JBits.alu_bits` (3 conjuncts, no `aluC`).

x86 imports: `XImg`: `JView` (was `NatEnc`, `JNorm`); `XTrans`: `JView` (was `JArmInst`, `JArmCand`), uses
`jViewBits`; `XTop`: `TopOn`, `GenWords` (was `NativeNano`).

### Measure (x86 closure = `X86K.*` + `JointCloseX86`)

| | before (52b8f82f) | after |
|---|--:|--:|
| in-repo modules in the closure | 544 | 498 |
| ARM-named modules (`Arm*`, `JArm*`, `Nat*`, `A64*`, `Native*`) | 49 | 2 |
| `Nano.SelfHost.CertArm.Src` (rv2arm source) in the closure | yes | no |
| Nano + X86K lines in the closure | 96,740 | 88,461 |
| `lake -f lakefile-x86.toml … build X86K JointCloseX86`, cold, 4 cores / 15 GB | 1099 jobs, 14m17s wall, 47m21s user | 1053 jobs, 14m19s wall, 47m09s user |
| warnings in that log | 122 | 109 |

The 2 left are `Nano.Codegen.JArm` and `Nano.Codegen.JArmTop`: compiler source. The x86 translator's own source
(`X86K/JX86.lean`, `JX86Top.lean`) imports them for the accessor layer `e20` … `e25` and Gen's buffer `e70`, `e72`;
renaming them means editing generator inputs. The 47 removed: `A64Sem`, `A64SemN`, `ArmEnc`, `ArmEncOK`, `ArmNat`,
`ArmNatTm`, `ArmRA`, `ArmRA2`, `ArmRA3`, `ArmTarget`, `JArmBits`, `JArmBitsL2`, `JArmBitsL4a/b`, `JArmCand`, `JArmCore`,
`JArmGen`, `JArmInst`, `JArmPass`, `JArmStep`, `JArmView`, `NatA/*` (15), `NatEnc`, `NatImg`, `NatImgLaws`, `NatSeg`,
`NatSim`, `NatT/*` (3), `NatTarget`, `NativeEnc`, `NativeNano`.

Build time: unchanged in wall time. The cold build is ConLeche (544 jobs) + Bridge (198) + the Nano front end; the
46 removed modules are small next to that (user time differs by 12 s, within noise). The gain is the import
structure, not speed.

## 2. One J dispatch, parametrised by the target relation

`Nano/Run/Target.lean`: `StepAtR Run P R j`, `StepLawsR Run P R` (15 fields, one per J constructor) and
`StepLawsR.step_ok` (the `cases` over the instruction at `pc`), for any run relation `Run : σ → σ → Prop`, any frame
type `ι` (what is fixed along a run), layout condition `P : ι → LayW → List J → Prop` and relation
`R : ι → LayW → List J → Nat × St → σ → Prop`.

| instance | frame `ι` | where | proved by |
|---|---|---|---|
| `JTarget.StepAt` / `StepLaws` (same names, same uses) | entry state | Target.lean | `rvSteps` (RvTarget), `armSteps` (ArmTarget): not edited |
| `GTarget.StepAt` / `StepLaws` / `StepLaws.step_ok` (new) | image × entry state | GTarget.lean | x86 `xSteps` (XLaws.lean) |

x86: the hand-written `cases` in `stepX` is gone; `xSteps : (x86Target M X W).StepLaws` has one field per kind (the
old arm bodies, through `x_at`, the twin of `rv_at` / `arm_at`), and `stepX := (xSteps S).step_ok …`. The native
AArch64 target does not use it (its unit is the atom, not the J instruction).

## What a 4th target or a new J constructor costs now

* 4th target: imports `PermTarget`, `JView`, `GenWords`, `CjUnique`, `TopOn`; no ARM file. If it is one block per J
  instruction: a `GTarget.StepLaws` instance and the dispatch is free.
* New J constructor, shared part: `jk` … `jop` and one case of `core0` (JView.lean), `CjU.V_*` / `encG_inj`
  (CjUnique.lean), one field of `StepLawsR` + one arm of `StepLawsR.step_ok` (Target.lean). Per target: one field of
  its `StepLaws` instance (a missing field is a compile error naming the constructor).

## Not done

| item | why |
|---|---|
| `JArmCand.acc20 … acc24` (accessors on `Cj.map encG` at index `p`, by `fA Cj p` with default 0) and x86 `XTrans.acc_at` (same, by `C[i]`) | Same content in two shapes. One lemma in JView.lean taking `JViewBits` would serve both; the ARM pass proofs use the `fA` shape in about 15 places. |
| `GTarget.Laws.ofSteps` (run-targets 3.4, second half): `seg`, `entry`, `vis_*`, `live_ret` from `StepLaws` for "every pc an anchor" images | 17 lines in `xLaws`; needs an image predicate (`∀ pc, I.vis pc`, nothing dead) in GTarget.lean. Worth doing with the 4th target, not before. |
| Rename `Nano.Codegen.JArm` / `JArmTop` (the shared accessor layer is not ARM) | Generator inputs. |
| `ArmRA.alu_facts` conjuncts 1, 5, 6 repeat `JBits.alu_bits` | Two `decide` proofs over 10 ops; merging changes 3 `obtain` patterns in ArmRA for no line gain. |

## Verification

Container: 4 cores / 15 GB, Lean 4.35.0-rc3, con-leche 3b37939f, Kraken 120924f9, DeepMind code-verification b0f729a.
`X86=1 ARM=1 ARM_JOBS=2 Testing/scripts/main_checks.sh` at 145ddea (the last code commit): no FAIL, 60m58s wall.

| step | result |
|---|---|
| generated | PASS: 222 inputs/outputs as recorded |
| spec | PASS: Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS: 8 finals on `[propext, Classical.choice, Quot.sound]` |
| leanchecker | PASS: `--fresh Joint`, `JointLean` |
| nocap, bridge (`lake build BridgeReal`), close_e2e (16/16), prelude | PASS |
| arm | PASS: JointCloseDM + ApcSrc + BlocksSrc build; `nano_theorem_dm` on the 3 standard axioms; `leanchecker --fresh JointCloseDM` exit 0 |
| x86 | PASS: X86K + JointCloseX86 build; `nano_theorem_x86` on the 3 standard axioms; leanchecker; objdump check, M1 native, test_jx86, image_check 28397 instructions, 0 mismatches |
| selfhost | PASS: SELFHOST GATE PASSED (fixpoints) |
| fuzz_lean, fuzz_qemu, fuzz_j, leanc | PASS |
| prelude_reexport | SKIP: `leanexport` not on PATH |
| rv, root, mathlib | SKIP: `../deps/sail-riscv-lean-435` is not on this machine |
| nk_lean | SKIP: not in this tree |

NOT verified here: `ROOT=1` (root package build, `nano_theorem_rv` and its pinned axiom list, `review_axioms.sh`,
NanoLib). Two things in it depend on this branch:

* `Nano/Run/RvTarget.lean` was NOT compiled (it imports the Sail model). It is not edited, but `rvTarget.StepAt` /
  `StepLaws` now unfold to `StepAtR` / `StepLawsR`. Its two uses (`rv_at`: `intro K C s0 pc st s b hl hR hc hS hs`;
  `rvSteps : rvTarget.StepLaws where addi rd rs imm := rv_at fun …`) have the same shape as `arm_at` / `armSteps`
  in ArmTarget.lean, which compiled unchanged. If it fails on S5, the fix is local to those two declarations, or
  revert commit 145ddea alone (part 2; part 1 does not depend on it).
* Every other file that mentions a moved or renamed name was compiled here by the x86 and ARM builds (each has an
  `.olean` under `Main/.lake`). `grep -rn 'ArmRA\.' Nano Arm Testing/x86 bridge/Bridge Main` shows only names that
  still live in `ArmRA*.lean`.

S5 / slot 6 should run `ROOT=1 Testing/scripts/main_checks.sh`.

The first "before" build was started in the working tree and had to be discarded (files were edited under it); the
numbers above are from two clean worktrees (base and this branch), each built cold with con-leche unbuilt and Kraken
prebuilt.
