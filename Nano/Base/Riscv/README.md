# Nano/Base/Riscv — the RISC-V (Sail RV64) side

Between the Sail RV64 model (`Lean_RV64D`, `../deps/sail-riscv-lean-435`) and the RISC-V headline
(`Nano/Main/RvTop.lean` `C_correctLO`). Compiler #1's RISC-V compilers and examples: Testing/notes/ARCHIVE.md.

| folder | role |
|---|---|
| `Steps/` | one-instruction lemmas on the model: `Step` (under `Cfg`), `Regs` (register file as `Fin 32 → BitVec 64`), register-generic `GenALU`/`GenMem`/`GenBranch`/`GenMul` with machinery `GenTac`/`GenRegs`/`Branch`, `MemStep`, symbolic executor `SailEval`, `WordsBase` |
| `Direct/` | `MemModel`: blocks of byte cells, layouts, separation / frame theorems |
| `Back/` | `TopCore` (`wordBytes`, `step_of_retires`, small facts between the model and `Spec/Top`), `LinkL` (one lemma, `obs_reg`: observed register = `getX`), `Halt` (`riscv_halts`: no step at an absent PC) |
