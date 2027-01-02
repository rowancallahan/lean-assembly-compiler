# Main — the headline theorems

A Lake package on con-leche's toolchain (4.37.0) that builds nano's sources (`NanoSrc`, from `../Nano`, `../Spec`)
and the bridge's (`BridgeSrc`, from `../bridge`) in ONE environment, so the machine half and the model half meet in one
statement. `packagesDir = ../bridge/.lake/packages` (shares con-leche's build with bridge/).

| file | kind | what |
|---|---|---|
| `Joint.lean` | spec (the statements and `Consts`, `MainIs`, `PreludeOk`) + proof | **the headline**, machine-generic: `nano_theorem`, `nano_theorem_loaded`: a model exists, and in EVERY model of con-leche `m input` means the output. Beside it: `model_exists`, `out_unique`, `out_exists`, `preludeOk_of_accepted`, `ev_exists`. Hypotheses: `emitXs src = .ok o`, `PreludeOk V pre`, and the machine's `CompileCorrect`. Old and new wording: `../Testing/notes/conleche/STATEMENT.md` |
| `JointLean.lean` | spec (`FrontEndOk`, `DeclsMatch`, `normF`, …) + proof | `nano_theorem_lean`: the same, read against Lean's own declarations (`FrontEndOk`: the emitted defs equal Lean's elaborated ones up to `normF`) |
| `CleanStop.lean` | proof (statement definitions: `../Nano/Main/CleanStop.lean`) | the companions of the headline for runs that stop (capacity: status −105; work memory: status −12), machine-generic: `nano_stop_capacity`, `nano_stop_memory`, `nano_outcome`, `nano_outcome_full`; per target in the `JointClose*.lean` files with suffix `_rv`, `_dm`, `_x86` |
| `JointCloseDM.lean` | proof (statements restated on `armDM`) | the headline on DeepMind AArch64: `nano_theorem_dm` (from `Arm/apc` `C_correct_native_release_armDM`) |
| `JointCloseX86.lean` | proof (statements restated on `x86K`) | **opt-in** headline on x86-64: `nano_theorem_x86` (from `X86K.C_correct_release_x86K`, `Testing/x86/X86K/XRelease.lean`). Uses the PROPOSED Spec file `Testing/x86/Spec/X86/Kraken.lean` (pending owner review; Testing/notes/TRUST_READ.md, X86_STATUS.md). Built only by `lakefile-x86.toml` |
| `JointCloseRV.lean` | proof (statement restated on `riscv`) | the headline on Sail RISC-V: `nano_theorem_rv` (`Joint.nano_theorem` with `compileC`, `H := NanoMain.C_correctLO`). Built by the ROOT package only (`../lakefile.toml`, lib `JointRV`: it needs the Sail RV model at `../deps/sail-riscv-lean-435`); `main_checks.sh` step `rv` (`ROOT=1`) |
| `JointAccept.lean`, `AcceptPin.lean`, `JointAccept{RV,DM,X86}.lean` | proof (statements: PROPOSAL, Testing/notes/ACCEPT.md) | `nano_theorem` from the compiler's answer alone: `nano_theorem_compiled`, `_loaded`, `_rv`, `_dm`, `_x86`; `AcceptPin` writes the statements out again, so a change is noticed |
| `Side/Corollaries/Joint.lean` | proof | earlier forms (`joint_gen`, `joint_gen_loaded`, `joint_close`, …); lib `Side`, not imported by the main line |
| `lakefile.toml` | build | libs NanoSrc, BridgeSrc, Joint (roots Joint, JointLean, CleanStop), Side |
| `lakefile-arm.toml`, `lake-packages-arm.json`, `ARM_BUILD.md` | build | the ARM build (adds DeepMind's `arm64`; `JointCloseDM`) |
| `lakefile-x86.toml`, `lake-packages-x86.json` | build | the x86-64 build (adds Kraken at `../../deps/kraken` @ 0ed346cb and the libs `X86Spec`, `X86K` from `../Testing/x86`; `JointCloseX86`) |

The RISC-V instance (`C_correctLO : CompileCorrect riscv compileC`) is in the root package (`Nano/Main/RvTop.lean`,
needs the Sail RV model); `JointCloseRV.lean` plugs it into `Joint.nano_theorem` as `H` (`nano_theorem_rv`; from the repo
root: `lake build JointCloseRV`).
`FrontEndOk` (JointLean) is a hypothesis; no script or gate builds a `FrontEndOk` term (design note:
Testing/notes/archive/NANO_LEAN.md, paused).
Build: `lake build Joint JointLean` (here); `lake -f lakefile-arm.toml --packages=lake-packages-arm.json build JointCloseDM`; `lake -f lakefile-x86.toml --packages=lake-packages-x86.json build JointCloseX86`.
Checked by `Testing/scripts/main_checks.sh` (steps joint, leanchecker, arm, x86). No running code here.

| kind | files | lines |
|---|--:|--:|
| proof | 10 | 845 |
| total | 5 | 652 |
