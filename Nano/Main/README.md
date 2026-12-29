# Nano/Main: the compiler C assembled, and its top theorems

Composes the stages `Nano/Lexer`, `Parser`, `Ownership`, `Codegen` through `Nano/Run` and `Nano/SelfHost` into the
owner's `CompileCorrect` / `CompileRuns` (`Spec/Top.lean`) for the compiler C. Lean namespace: `NanoMain` (a few files
use `Templates` or `Proven.Top`). The top-level folder `Main/` (headline `Joint.lean`) is a different folder.

## Where to start
`REVIEW.lean`: the RISC-V final theorems, their `#print axioms`, and every definition to trust
(`lake build Nano.Main.REVIEW`; notes `Testing/notes/archive/NANO_V2_REVIEW.md`).
`Testing/scripts/review_axioms.sh` checks the axioms against the pin.

## The driver
`SemDefs.lean:21-22`:
```
mC x = if C.l10 x == 1 then C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []
```
`l10` layout check, `s10` lexer, `t10` desugar, `y16` parser, `u10` numerals, `o41` ownership check, `g41` code
generator (RV64 bytes). Empty output means the text is rejected.

## Contents (all 25 `.lean` files; `ls Nano/Main/*.lean`)
| file | what |
|---|---|
| `Prelude.lean` | the primitives of the nano subset (`rd`, `len`, `put`, `Buf`, `bget`, ...), root namespace |
| `Chain.lean` | constants `k0 k1 k255` and the byte writer `q0` shared by the stages (namespace `C`) |
| `SemCore.lean` | the meaning `Sem` of a resolved program and `κC`. Imports `ParSpec`, `Nano/Base/OpTab`, `CmpTab`: `Sem` reads the operator and comparison tables |
| `SemDefs.lean` | driver `mC`, stage props `ParStage` / `LinearK`, driver facts |
| `Sem.lean` | lexer facts (`lexes_len`); imports `SemDefs.lean` |
| `SemSelf.lean` | `Sem` agrees with the older meaning `SemOld` on programs with no self-call |
| `SemStable.lean` | the depth-indexed self meaning `defMeanR` does not depend on the depth once it is large enough |
| `NoCapCore.lean` | `NoCap'`, a form of the run premise `ExprSpec.NoCap` stated with the front-end spec relations. Used only by `Nano/Expr/NoCapIff.lean` (`noCap_iff`); no headline statement uses `NoCap'` |
| `Compile.lean` | source texts `SrcC`, `srcRun`, work bound `spaceC`, `compileC`, `compiler_correctG` (front end) |
| `Frees.lean` | the frees end to end: the code has the value of the program without them (RISC-V) |
| `DBStageE.lean` | Gen's field bounds for parsed programs, from the width cap |
| `ParCapBnd.lean` | parser width cap gives the bounds of a parsed program (`parsed_bnd`) |
| `HaltFrame.lean` | an address absent at the start stays absent at the finish (machine-independent; imports `Spec.Top` only) |
| `TopOn.lean` | top theorems over a target: `C_correct_g`, `C_runs_g` (`GTarget`, `GenOKG`); `C_correct_on`, `C_runs_on` (`JTarget`, `GenOK`); `compileGen`, `EncOK`, `compileOn` |
| `CleanStop.lean` | what a run does when it stops at the capacity (status −2) or lacks work memory (status −1): `StopsWith`, `EndsWith`, `CompileOutcome`; proved over a target: `C_outcome_g`. Reader level: `Main/CleanStop.lean` |
| `RvTop.lean` | RISC-V (Sail model): `C_correctLO`, `C_runsO`, `C_runs` |
| `NativeEnc.lean` | AArch64 through a translator `enc` of Gen's bytes that meets `EncOKN`: `C_correct_nativeE`, `C_runs_nativeE` |
| `NativeNano.lean` | the AArch64 compiler in nano, `genNano`, `compileNano`; `C_correct_nano`, `C_runs_nano` given `StepOK` |
| `NativeRelease.lean` | `C_correct_native_release`, `C_runs_native_release`: `compileNano` with `StepOK` supplied; premise `A64SemN` only |
| `ArmTop.lean` | AArch64 over the abstract steps `A64Sem`: `C_correct_armG`, `C_runs_armG`, and the rv2arm route `C_correct_rv2arm`, `C_runs_rv2arm` |
| `NativeTop.lean` | AArch64 via `GenArm` (`genNative`): `C_correct_native`, `C_runs_native`, given the bundle `NativeTemplatesOK` (not proved) |
| `SelfLink.lean` | C's own text means `mC`, with the source link as hypothesis `hsrc`: `self_meaning`, `self_computes`, `self_correct` |
| `SelfC.lean` | the same for the actual text `SrcGen.X0`, `hsrc` discharged: `self_meaning_C`, `self_computes_C`, `self_correct_C` |
| `RunsTopO.lean` | `self_runs_C`: `CompileRuns` for C's own source text |
| `REVIEW.lean` | owner review file: statements, trusted definitions, `#print axioms` |

## Current state
* RISC-V: `C_correctLO : CompileCorrect riscv compileC` and `C_runsO` (`RvTop.lean`), on the Sail RISC-V model.
* AArch64: proved on DeepMind's model only. `C_correct_native_release` (`NativeRelease.lean`) holds for every machine
  with the abstract steps `A64SemN`; `Arm/apc/Blocks/ArmDMRelease.lean` instantiates it
  (`C_correct_native_release_armDM`), and `Main/JointCloseDM.lean` (`nano_theorem_dm`) uses that. The Sail ARM model
  is not in the tree.
* The other AArch64 files are other routes to the same kind of statement. `NativeEnc` and `NativeNano` are on the
  import path to `NativeRelease` (`NativeEnc` is also imported by `Arm/apc/Blocks/ArmDMETop.lean`). `ArmTop`
  (rv2arm, `EncOK`) is imported by `Arm/apc/Blocks/ArmDMTop.lean`. `NativeTop` still takes `NativeTemplatesOK` as a
  premise (imported by `Arm/apc/Blocks/ArmDMNTop.lean`).
* x86-64 is not in this folder: `Testing/x86/X86K/`, plugged in by `Main/JointCloseX86.lean`.
* The bootstrap fixpoint is a test (`Testing/nano/v2self/boot/fixpoint.sh`), not a proof.
  `compileC s = some _` is not kernel-proved for any text (see `REVIEW.lean`).

## Design decisions
* The top theorems are proved once over a target (`TopOn.lean`); the per-ISA files are thin instances.
* They quantify over a generator `gen : source -> code bytes` (`GenOK`), not over a re-encoding of Gen's RV bytes
  (`EncOK`): a native generator need not be a post-translator of RV output. `compileOn enc` and `EncOK` are kept as
  the instance `gen = enc ∘ mC` (`compileOn_gen` is `rfl`).
* `GenOK` carries no width, block-size or jump-range condition; those stay in the target (`tbytes`, `valid`, `Laws`).
* `GenOK` includes `gen x ≠ [] → mC x ≠ []` because the front-end theorem `compiler_correctG` is stated for `mC`.

## The generator interface (`TopOn.lean`)
```
GenOK T gen := ∀ x, gen x ≠ [] → mC x ≠ [] ∧
  ∀ c Cj, Cj.length < 2^18 → (∀ j ∈ Cj, JOK j) → mC x = g40 16777216 c (Cj.map encG) 0 [] →
    gen x = tbytes T Cj ∧ T.valid Cj
```
A generator owes: its bytes for `x` are the target's bytes of `x`'s J program, and that program is valid for the
target. `Cj.length < 2^18` and `JOK` are facts it may use, not obligations.

## Inputs from other folders
* `Nano/Run/HostOk.lean`, `HostOom.lean`: for a target `T` with `T.Laws`, the code bytes `tbytes T Cj` of Gen's J
  program run correctly / report out of memory.
* `Nano/SelfHost/Bridge/MainShift4.lean` (`shiftInv`), `Nano/SelfHost/Cert/`, `Nano/SelfHost/SrcLink/` (certificate
  and source link for C's own text).

## Limits
* `Cj` is identified through Gen's RV words (`mC x = g40 … (Cj.map encG)`), and `gen x ≠ []` must imply `mC x ≠ []`:
  a native generator is still related to C's RV output.
* `tbytes T Cj` (`Nano/Run/HostGen.lean`) is `T.enc j` as 32-bit little-endian words, `blockLen` words per J
  instruction. A variable-length target (x86-64) uses the general `GTarget` (`Nano/Run/{Target,GTarget}.lean`).
* `hwin : 2^31 ≤ ramStart` on the top theorems (position lemmas of the exact work bound).

## Build / check
```
lake build Nano.Main.RvTop Nano.Main.NativeRelease Nano.Main.REVIEW
Testing/scripts/review_axioms.sh        # prints "OK: <n> theorems, axioms as pinned"
```
Rules: no `sorry`, no new axioms, no `native_decide` / `bv_decide` / `extern`; `Spec/` is the owner's.
