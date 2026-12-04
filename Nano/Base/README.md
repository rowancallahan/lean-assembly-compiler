# Nano/Base — support the headline proofs build on

What is left of the earlier compiler infrastructure after consolidation (2026-12-04): only modules a headline theorem
(Joint, JointCloseDM, REVIEW) imports. Compiler #1 itself (optimiser, front ends, examples, its RISC-V and ARM
instances) is recoverable as listed in Testing/notes/ARCHIVE.md.

| folder | what | used by |
|---|---|---|
| `Compiler/` | the machine interface (`Iface`), Hoare-style logic, expression/memory/array/frame lemmas, `AllocSpec` | `Nano/Run`, `Arm/apc` (lib `Compiler`) |
| `Riscv/Steps/` | RISC-V step lemmas on the Sail RV64 model (`Step`, `Regs`, `GenALU`, `GenMem`, `GenBranch`, …) | the RISC-V target (`Nano/Run/RvTarget`) |
| `Riscv/Back/` | `TopCore` (Implements1 → `Spec/Top` adapter), `LinkL` (`CompileCorrectRV` → `CompileCorrect`), `Halt` | `Nano/Main/RvTop` |
| `Riscv/Direct/` | `MemModel` (memory as seen through the RV model) | `Riscv/Steps` |
| `V2/` | nano V2 language, semantics, flat encoding, simulator, encoder (`Lang`, `Sem`, `Flat`, `Sim`, `Enc`, `Gen`, `Expr`) | `Nano/Run` (J machine), `Arm/apc` |

`Riscv/` and `V2/{Enc,Sim}` need the Sail RV model (`../deps/sail-riscv-lean-435`); `Compiler/` and the rest of `V2/` are model-free.
