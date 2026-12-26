# ARM_BLT: the native ARM route accepts `blt` (signed `<`)

Branch keep_round1_armblt, base keep_round1_final-green @ 752ec3d0.

## The problem (confirmed by a run before the change)
Gen emits `blt a, b, +2; jal 0, else` for the signed IF idiom `if a + 2^63 < b + 2^63 then … else …` (Gen.lean `g57`/`g58`).
The J → ARM translator (`Nano/Codegen/JArm.lean`, `e25`) had no kind for funct3 4 and its spec had `jk (.blt ..) = 0`, so
`natEncJ` / `compileNano` were `none` for every such program.
Run: `edge_blt/slt.lean` → B2 gives 1524 bytes of RISC-V (2 `blt` words), runs on qemu-riscv64; the translator
`jarm_rv.bin` returned 0 bytes.

Two statements in the task text do not hold in the tree:
* **x86 does not accept `blt` either**: `X86K.xok_blt : xok N i (.blt a b o) → False` (Testing/x86/X86K/XStep.lean), and the
  x86 translator returned 0 bytes on the same program. There was no x86 `blt` to mirror. Not changed here: x86 still rejects
  (`e140` gives 0 for kind 15). FEATURE_BLOCKERS.md row 8 already lists it.
* GenArm (`a31`, GA_arm.bin) accepts these programs, but it does not emit a signed branch: it has no `g57` case and
  compiles the idiom as two adds and an unsigned compare.

## The change
One new atom, the same shape as `bgeu` (code 12):

| layer | file | what |
|---|---|---|
| translator (nano) | Nano/Codegen/JArm.lean | `e25`: funct3 4 → kind 15; `e21`/`e22`/`e23`: kind 15 reads the branch fields; `e35`: kind 15 → atom code 23; `e37` (both registers `mr`), `e43`/`e65` (target), `e40`: `subs x16, xa, xb; b.lt` (`0x5400000B`) |
| spec | Nano/Run/NatImg.lean | `NTm.blt a b off`: `j`, `tg`, `a` (`bc 11`), `ok`, `reads` |
| spec | Nano/Run/NatEnc.lean | `jk` = 15, `jA`/`jB`/`jC` = the branch fields, `candC` 23, `mkAtom` 23 |
| machine proof | Nano/Run/NatA/Bgeu.lean | `asim_blt` (from `n_cmpbr` with c = 11 and `SignedCmp.bias_lt_iff`, as `armSteps.blt` of rv2arm) |
| machine proof | Nano/Run/ArmNat.lean | `n_cmpbr`: hypothesis `c < 4` → `c < 4 ∨ c = 11` (what `A64Sem.cmpbr` already states) |
| dispatch | Nano/Run/NatSeg.lean | `asim_all`: the `.blt` case |
| translator = spec | Nano/Run/JView.lean (was JArmBitsL2.lean) | `e25o`, `gA`/`gB`/`gC` follow the source; the `blt` case of `core0` is now the same as `bltu`'s |
| translator = spec | Nano/Run/JArmStepB.lean | `stepAt_12` became one `enum_lemmas` template giving `stepAt_12` and `stepAt_23` |
| translator = spec | Nano/Run/JArmStep.lean, JArmStepAll.lean | code 23 in `candC_codes`, `stepOK_of`, `stepOK` |

No new field in `A64Sem` / `A64SemN`, so nothing in Arm/apc (the DeepMind side) changes: `cmpbr` already covers LT (11).
Not fused with the `jal` that follows (the `cj` atoms use the inverted condition; a fused form needs GE, which `cmpbr` does
not have). Cost: 3 words (`subs; b.lt; b`) instead of 2 per signed IF.
The shared accessor layer changed (`e25`, `e21`–`e23`, `jk`, `jA`–`jC`), which x86 reads too (`JX86`, `XTrans`): the x86
translator's own code changes by these lines; its accept set and output do not (kind 15 is rejected by `e140`).
No file under Spec/, no model, no headline statement changed. No file listed in generated.sha256 changed (JArm.lean is not
an input of a generated file).

## Tests
* `Testing/nano/v2self/native_arm/edge_blt/{slt,minmax}.lean`, run by `test_jarm.sh` (RISC-V = translated = GenArm).
  A separate directory: `test_jx86.sh` also runs `edge/`, and x86 rejects `blt`.
* `test_jarm.sh`: `od -v` (a repeated output line was printed as `*`, at a position that depends on the shim's name).
* `spec/spec_cmp.lean` decodes `blt`.

## NativeTemplatesOK (review note run-targets.md, row 3.13)
`NanoMain.NativeTemplatesOK M X W` (Nano/Main/NativeTop.lean:23) is the premise of the GenArm route (`compileNative` =
C's front end + `C.a31`): a relation `V`, `laws : NatLawsOK M X W V` and `gen : GenOKG (natTarget M X W V) genNative`.
`laws` exists for the relation `NatV` (`natLawsOK`, NatSeg.lean). `gen` does not: it says GenArm's output is an image of
the J program Gen emits for the same source, i.e. a lockstep proof of GenArm (`a24`/`a25`, 400 lines of nano) against Gen.
Not small; not attempted. It is not on the headline path (`C_correct_native_release` uses the translator and needs no
premise); its only use is `Arm/apc/Blocks/ArmDMNTop.lean`.

## main_checks result (this box, 15 GB, ARM=1 ARM_JOBS=2 X86=1)

No FAIL. PASS: generated, spec, joint, leanchecker, nocap, bridge, close_e2e,
arm (JointCloseDM + all of Arm/apc, leanchecker --fresh), x86, selfhost,
fuzz_lean, fuzz_qemu, fuzz_j, leanc.
SKIP (S5 must run with ROOT=1): rv, root, mathlib — `../deps/sail-riscv-lean-435`
is not on this box. nk_lean is not in this tree.
