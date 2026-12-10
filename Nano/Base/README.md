# Nano/Base — support the headline proofs build on

What is left of the earlier compiler infrastructure after consolidation (2026-12-04): only modules a headline theorem
(Joint, JointCloseDM, JointCloseX86, REVIEW) imports. Compiler #1 itself (optimiser, front ends, examples, its RISC-V and ARM
instances) is recoverable as listed in Testing/notes/ARCHIVE.md.

| folder | kind | what | used by |
|---|---|---|---|
| `Compiler/` | proof | the machine interface (`Iface`), Hoare-style logic, expression/memory/array/frame lemmas, `AllocSpec` | `Nano/Run`, `Arm/apc` (lib `Compiler`) |
| `Riscv/Steps/` | proof | RISC-V step lemmas on the Sail RV64 model (`Step`, `Regs`, `GenALU`, `GenMem`, `GenBranch`, …) | the RISC-V target (`Nano/Run/RvTarget`) |
| `Riscv/Back/` | proof | `TopCore` (Implements1 → `Spec/Top` adapter), `LinkL` (`CompileCorrectRV` → `CompileCorrect`), `Halt` | `Nano/Main/RvTop` |
| `Riscv/Direct/` | proof | `MemModel` (memory as seen through the RV model) | `Riscv/Steps` |
| `OpTab.lean` | spec (data) | THE binary-operator table: one row per `.bin op` / J `.alu op` code 1..10 (token tag, precedence, Lean value, ALU value, RV64 encoding, AArch64 word, Lean constants, zero guard, x86 hook), `OpOk`, `row_cases`; `aluf`, `binR`, `binop`, `binX`, `aluC`, … are lookups into it (Testing/notes/TABLES.md: how to add an operator) | Sem, parser, Gen, bridge, `Nano/Run`, `Arm/apc` |
| `V2/` | code: `Lang`, `Gen` (the v2 small back end); proof: `Sem`, `Flat`, `Expr`, `Enc`, `Sim` | nano V2 language, semantics, flat encoding, simulator, encoder (`Lang`, `Sem`, `Flat`, `Sim`, `Enc`, `Gen`, `Expr`) | `Nano/Run` (J machine), `Arm/apc` |

`Riscv/` and `V2/{Enc,Sim}` need the Sail RV model (`../deps/sail-riscv-lean-435`); `Compiler/` and the rest of `V2/` are model-free.

| kind | files | lines |
|---|--:|--:|
| code | 2 | 545 |
| spec | 1 | 127 |
| proof | 30 | 3,894 |
| total | 33 | 4,566 |
