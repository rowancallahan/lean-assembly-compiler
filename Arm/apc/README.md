# `Arm/apc`: the ARM back-end proof on DeepMind's AArch64 model

Lean 4.35.0-rc3. The ARM proof is against DeepMind's model only. The result is

    theorem C_correct_native_release_armDM :
        CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNano

in `Blocks/ArmDMRelease.lean` (with `C_runs_native_release_armDM` for `CompileRunsLoaded`); `Main/JointCloseDM.lean`
plugs it into the headline. Kind: proof throughout (`Blocks/ArmBlockDefs.lean`, `Blocks/Enc.lean`, `Apc/Small.lean`
hold the encodings and the small machine the proofs read; no running code).

## Dependency (not in this repo)

`github.com/google-deepmind/code-verification` (Apache-2.0) at commit `b0f729a`, package `arm64`
(`arm64-semantics/Arm64`). Referenced by path from `lakefile.toml` and `Main/lakefile-arm.toml`
(`/home/user/deps/code-verification`), never copied or edited. Set-up:

    cd /home/user/deps && git clone --filter=blob:none --no-checkout --sparse https://github.com/google-deepmind/code-verification.git
    cd code-verification && git sparse-checkout set arm64-semantics/Arm64 && git checkout b0f729a

Facts about their repository and semantics: `NOTES.md`.

## Build

* Gate: `Main/lakefile-arm.toml` (libs `ApcSrc`, `BlocksSrc`), run by `ARM=1 Testing/scripts/main_checks.sh`, step `arm`.
* Standalone: `lake build Blocks` in this directory (`lakefile.toml`; it takes the `Spec` and `Nano` sources from
  the repo root).

## Files

`Apc/` (the files `Blocks` imports):

| file | what |
|---|---|
| `Small.lean` | the small machine: `AState` (x0..x30, NZCV), `armStep`, the word list `emitted`; imports no model |
| `Flags.lean` | the result and NZCV identities of add / `subs`, by hand (`add_res`, `sub_res`, `sub_c`, `sub_v`, `imm0_*`) |
| `Agree.lean` | `Pg` (the program: no syscalls, no extern hooks), `abs : Arm64.State → AState`, `Agree w` for one word per class |
| `Sym.lean` | decoding of words with symbolic fields from the known opcode bits (`tst_false`, `tst_true`, `tst_eq`) |
| `Mach.lean` | `apc (L : Lay) : Machine`: the 9 laws of `Nano/Base/Compiler/Iface.lean` on `Arm64.Step`; `okS`, `memV` |
| `Mem8.lean` | 8-byte memory: `read64` / `write64` against the byte view, stores keep permissions and the code |

`Blocks/`:

| files | what |
|---|---|
| `Base`, `Imm`, `Reg`, `Branch`, `Mem` | one step lemma `dm_*` per instruction form (shape and list: `Blocks/NOTES.md`) |
| `ArmBlockDefs`, `Enc` | rv2arm's block definitions (copy of `Testing/nano/v2self/arm/ArmBlock.lean`, see its header) and the mask / field facts of its words |
| `Frame`, `Block`, `MemLem`, `KAddi`, `KAlu`, `KShift`, `KBr`, `KMem`, `BlockOK` | rv2arm block correctness per J kind (`blk_*`), `blockOKD` |
| `ArmDM` | the proof-side machine `Proven.Apc.Blocks.armDM`, `obsDM`, permissions `XD` / `WD`, the first `F_*` field lemmas |
| `A64DM`, `A64Inst` | `a64DM : JT.A64Sem armDM XD WD` (`Nano/Run/A64Sem.lean`) |
| `A64DMN` | `a64DMN`: the seven extra forms of `Nano/Run/A64SemN.lean` |
| `HaltDM` | `armDM_halts : HaltsAbsent armDM` (Spec's machine) |
| `ArmDMTop` | `obs_spec`, `armDM_lift`; `C_correct_armDM` / `C_runs_armDM` (C, then rv2arm) |
| `ArmDMNTop`, `ArmDMETop`, `ArmDMNanoTop` | native tops that still carry a premise (`NativeTemplatesOK`, `EncOKN`, `JT.StepOK`) |
| `ArmDMRelease` | the release theorems above (`ArmDMNanoTop` with `JT.stepOK`) |
| `ExprDM` | `expr_armDM`, `self_expr_armDM`, `entry_armDM` |
| `Axioms*.lean` | `#print axioms` of the lemmas and tops (expected: `propext, Classical.choice, Quot.sound`) |
| `check_copy.sh` | diffs `ArmBlockDefs.lean` against `ArmBlock.lean`; run by no gate |

## Two machines

`Blocks/ArmDM.lean` defines a proof-side `Proven.Apc.Blocks.armDM` (observation `obsDM`, through `abs`).
`ArmDMTop.obs_spec` proves its observation equal to that of `Spec/ARM/DeepMind.lean`, and every top theorem is stated
on Spec's `Proven.Top.armDM`.

Removed trees (compiler #1's ARM instance, the Sail bridge, `check.sh`, `test/`): Testing/notes/ARCHIVE.md.
