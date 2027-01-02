# Nano/Base — support the headline proofs build on

The earlier compiler infrastructure that a headline theorem (Joint, JointCloseDM, JointCloseX86, REVIEW) imports,
plus the operator and comparison tables and the enumeration tactic. Compiler #1 itself (optimiser, front ends, examples, its RISC-V and ARM
instances) is recoverable as listed in Testing/notes/ARCHIVE.md.

| folder | kind | what | used by |
|---|---|---|---|
| `Compiler/` | proof | the machine interface (`Iface`), Hoare-style logic, expression/memory/array/frame lemmas, `AllocSpec` | `Nano/Run`, `Arm/apc` (lib `Compiler`) |
| `Riscv/Steps/` | proof | RISC-V step lemmas on the Sail RV64 model (`Step`, `Regs`, `GenALU`, `GenMem`, `GenBranch`, …) | the RISC-V target (`Nano/Run/RvTarget`) |
| `Riscv/Back/` | proof | `TopCore` (`wordBytes`, `step_of_retires`), `LinkL` (`obs_reg`), `Halt` (`riscv_halts`) | `Nano/Run/RvTarget`, `Nano/Main/RvTop` |
| `Riscv/Direct/` | proof | `MemModel` (memory as seen through the RV model) | `Riscv/Steps` |
| `OpTab.lean` | spec (data) | THE binary-operator table: one row per `.bin op` / J `.alu op` code 1..10 (token tag, precedence, Lean value, ALU value, RV64 encoding, AArch64 word, Lean constants, zero guard, x86 hook), `OpOk`, `row_cases`; `aluf`, `binR`, `binop`, `binX`, `aluC`, … are lookups into it (Testing/notes/TABLES.md: how to add an operator). `Sem` reads column `lean` and `OpOk`, so the table is part of the meaning of the source language. The parser keeps its own table `ParSpec.opInfo`, checked against this one by `MainTyP.opInfo_tab`; C's `Gen` does not read it | `Nano/Main/SemCore`, `Nano/Expr`, bridge, `Nano/Run`, `Arm/apc` |
| `CmpTab.lean` | spec (data) | THE comparison table: one row per `.ite cmp` code (1 `==`, 2 `<`, 3 = machine-only signed `<`): meaning `sem`, source codes `CmpOk`, branch kind `br` / `swap`, `taken_iff`. `Sem` reads `CmpOk` and `sem` (Testing/notes/TABLES.md: how to add a comparison) | `Nano/Main/SemCore`, `Nano/Expr/ExprSpec`, `Nano/Codegen/GenRef`, `Nano/Run/EVX` |
| `U64.lean` | proof | shared `UInt64` / `Nat.toUInt64` facts (`U64.toU_toNat`, `toU_inj`, `toNat_add`, `land255`, ...); Lean core only | every stage's proofs (`Nano/Lexer`, `Parser`, `Codegen`, `Run`), `Testing/x86/X86K` |
| `BufLemmas.lean` | proof | shared `Buf` read/write lemmas, namespace `BufL` (`bget_bset`, `bget_bset_other`, `length_bset`, `getD_set`, ...); imports only `Nano/Main/Prelude` (was `Nano/Codegen/BufL.lean`) | `Nano/Lexer`, `Parser`, `Ownership`, `Codegen` |
| `Enum.lean` | tactic | proof by enumeration: tactic `enum_cases`, command `enum_lemmas` (Testing/notes/ENUM_GADGET.md) | `Riscv/Steps/Regs`, `Nano/Parser/ParRun{Small,WFStep,WFInv}`, `Nano/Run/JArmStepB`, `bridge/Bridge/GenBits` |
| `V2/` | code: `Lang`, `Gen` (the v2 small back end); proof: `Sem`, `Flat`, `Expr`, `Enc`, `Sim` | nano V2 language, semantics, flat encoding, simulator, encoder (`Lang`, `Sem`, `Flat`, `Sim`, `Enc`, `Gen`, `Expr`) | `Nano/Run` (J machine), `Arm/apc` |

`Riscv/` and `V2/{Enc,Sim}` need the Sail RV model (`../deps/sail-riscv-lean-435`); `Compiler/` and the rest of `V2/` are model-free.

| kind | files | lines |
|---|--:|--:|
| code (`V2/Lang`, `V2/Gen`) | 2 | 545 |
| spec (`OpTab`, `CmpTab`) | 2 | 259 |
| tactic (`Enum`) | 1 | 132 |
| proof | 31 | 3,850 |
| total | 36 | 4,786 |

Counted with `find Nano/Base -name '*.lean' | xargs wc -l` (2026-12-13).
