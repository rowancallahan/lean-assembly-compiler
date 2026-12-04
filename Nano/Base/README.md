# Nano/Base — support the headline proofs build on

What is left of the earlier compiler infrastructure after consolidation (2026-12-04): only modules a headline theorem
(Joint, JointCloseDM, REVIEW) imports. Compiler #1 itself (optimiser, front ends, examples, its RISC-V and ARM
instances) is recoverable as listed in Testing/notes/ARCHIVE.md.

| folder | kind | what | used by |
|---|---|---|---|
| `Compiler/` | proof | the machine interface (`Iface`), Hoare-style logic, expression/memory/array/frame lemmas, `AllocSpec` | `Nano/Run`, `Arm/apc` (lib `Compiler`) |
| `Riscv/Steps/` | proof | RISC-V step lemmas on the Sail RV64 model (`Step`, `Regs`, `GenALU`, `GenMem`, `GenBranch`, …) | the RISC-V target (`Nano/Run/RvTarget`) |
| `Riscv/Back/` | proof | `TopCore` (Implements1 → `Spec/Top` adapter), `LinkL` (`CompileCorrectRV` → `CompileCorrect`), `Halt` | `Nano/Main/RvTop` |
| `Riscv/Direct/` | proof | `MemModel` (memory as seen through the RV model) | `Riscv/Steps` |
| `V2/` | code: `Lang`, `Gen` (the v2 small back end); proof: `Sem`, `Flat`, `Expr`, `Enc`, `Sim` | nano V2 language, semantics, flat encoding, simulator, encoder (`Lang`, `Sem`, `Flat`, `Sim`, `Enc`, `Gen`, `Expr`) | `Nano/Run` (J machine), `Arm/apc` |

`Riscv/` and `V2/{Enc,Sim}` need the Sail RV model (`../deps/sail-riscv-lean-435`); `Compiler/` and the rest of `V2/` are model-free.

| kind | files | lines |
|---|--:|--:|
| code | 2 | 545 |
| proof | 29 | 6,620 |
| total | 31 | 7,165 |
