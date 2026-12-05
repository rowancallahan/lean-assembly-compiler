# Main — the headline theorems

A Lake package on con-leche's toolchain (4.35.0-rc3) that builds nano's sources (`NanoSrc`, from `../Nano`, `../Spec`)
and the bridge's (`BridgeSrc`, from `../bridge`) in ONE environment, so the machine half and the model half meet in one
statement. `packagesDir = ../bridge/.lake/packages` (shares con-leche's build with bridge/).

| file | kind | what |
|---|---|---|
| `Joint.lean` | spec (the statements and `EmittedModel`, `DenotesMainV`) + proof | **the headline**, machine-generic: `nano_theorem` (= `nano_correct` restated), `nano_correct`, `nano_close` and their `_loaded` forms; `EmittedModel`, `ev_exists`. Hypotheses: `emitXs src = .ok o`, `Close.PreludeOk pre envPre`, and the machine's `CompileCorrect` |
| `JointLean.lean` | spec (`FrontEndOk`, `DeclsMatch`, `normF`, …) + proof | `nano_correct_lean`: the same, read against Lean's own declarations (`FrontEndOk`: the emitted defs equal Lean's elaborated ones up to `normF`) |
| `JointCloseDM.lean` | proof (statements restated on `armDM`) | the headline on DeepMind AArch64: `nano_theorem_dm`, `nano_correct_dm`, `joint_close_dm` (from `Arm/apc` `C_correct_native_release_armDM`) |
| `Side/Corollaries/Joint.lean` | proof | earlier forms (`joint_gen`, `joint_gen_loaded`, `joint_close`, …); lib `Side`, not imported by the main line |
| `lakefile.toml` | build | libs NanoSrc, BridgeSrc, Joint (roots Joint, JointLean), Side |
| `lakefile-arm.toml`, `lake-packages-arm.json`, `ARM_BUILD.md` | build | the ARM build (adds DeepMind's `arm64`; `JointCloseDM`) |

The RISC-V instance (`C_correctLO : CompileCorrect riscv compileC`) is in the root package (`Nano/Main/RvTop.lean`,
needs the Sail RV model); plug it into `Joint.nano_theorem` as `H`.
Build: `lake build Joint JointLean` (here); `lake -f lakefile-arm.toml --packages=lake-packages-arm.json build JointCloseDM`.
Checked by `Testing/scripts/main_checks.sh` (steps joint, leanchecker, arm). No running code here.

| kind | files | lines |
|---|--:|--:|
| proof | 4 | 622 |
| total | 4 | 622 |
