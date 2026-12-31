# Errors planted in our machine files: which ones does a proof notice?

Our files between a processor model and the theorem: `Spec/Top`, `Machines`, `Riscv`, `RiscvMachine`, `Loader`, `ARM/DeepMind`, and `Testing/x86/Spec/X86/Kraken`.
One error at a time; then every module between that file and the main theorem was checked again, in a copy (6 to 85 modules). Lean 4.37.

**Nothing in Spec/ was wrong.** But the compiler's proofs notice only errors that make the statement STRONGER. These five made it weaker, and all old proofs still passed:
| Planted | Effect | Caught now by |
|---|---|---|
| **a start assumption that contradicts another one** | the main theorem speaks of nothing | `start_exists_rv`, `_dm`, `_x86` |
| RISC-V: a trap counts as a step | a faulting program counts as running on | `rv_step` |
| RISC-V: `s11` missing in `kept` | the caller may lose a register | `kept_rv` |
| ARM: `sp` missing in `kept` | the same | `kept_arm` |
| x86-64: a RAM of 16 bytes | the theorem speaks of nothing | `start_exists_x86` |

An extra assumption that is only odd (the return register is also 0) survived too; `start_exists_…` catches it.
With the store outside memory on x86-64 (`KLoad.lean`) this makes seven.

**Noticed by the old proofs** (some only because of how the proof is written): RISC-V: no check for retirement, an absent byte shown as 0, two registers swapped, an empty RAM, `Cfg` impossible (two ways).
ARM: a step after the stop, an absent byte shown, sp shown as 0, an empty or tiny RAM, writable never, or only readable, or also executable, executable never, `configured` always true.
All: the loader's promise too wide, longest input 0, return address in the input, return address at a multiple of 8, work block at 16, `Outside` one byte short, `Halted` always true. x86-64: executable never.

**New files, nothing in Spec/ changed:**
* `Nano/Main/StartExists.lean`, `StartRv.lean`, `Arm/apc/Blocks/StartDM.lean`, `Testing/x86/X86K/StartX86.lean`: for every code, every input of at most 2^20 bytes and all block sizes that fit in RAM (2 GiB on RISC-V, 1 GiB on the others) there is a start state. On ARM and x86-64 it also has the page permissions. Such a proof existed once for RISC-V and one input (`VacuityTop.lean`); it was removed with `Legacy/`, and `StartCorrect` has grown since.
* `rv_step`: a step is exactly an instruction that the Sail model retires. `dm_stopped`: on ARM a state that has stopped takes no step.
* `Nano/Main/SpecMeans.lean`: `kept`, `Outside`, `Halted` and `Runs` said a second time in other words. This is a double entry, no proof that the calling convention is right.

**Not covered:** the models themselves; and the script that planted the errors is not in the repository.
