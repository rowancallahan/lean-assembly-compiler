# Read me first

Proved: `theorem safety : Safety image` (`Restricted/KernelSafe.lean`). Whatever the program does,
no block outside its write rights changes, the kernel never reaches `panic`, and in Machine mode
there is always a next step. Not proved: `Alike`.

## Read, in this order
| file | lines | what |
|---|---|---|
| `Box/Interface.lean` | 124 | rights, requests, what the box should do (`Promise`, `Serves`) |
| `Restricted/Kernel.lean` | 202 | driver contracts, `Step`, `NanoDoes`, `Boot`, `Fits`, `Safety` |

## Assumed
1. The Sail model is the processor: QEMU and any chip behave as it does, with one hart.
2. `blk_init` returns the number of blocks and touches only its queue (`InitDoes`).
3. `blk_io` reads or writes the one block asked for, and touches only its queue and buffer (`IoGives`).
4. `putn` shows the bytes asked for and changes no memory (`PutDoes`).
5. The disk reads what it holds and writes no block but the one named (`Driver.Good`).
6. nano's compiled `decide` returns what the Lean function `m` returns, stays in its code, and can always step (`NanoDoes`).
7. The model's four unknown hooks change no rights register and lose no register or byte (`QuietHooks`).
8. They write no memory (`QuietMemory`).
9. They write no device register (`QuietDevices`).
10. `cancel_reservation` changes nothing (`SilentCancel`).
11. The machine starts in Machine mode with the system loaded, PMP closed, and the unwritable bits of mstatus as after a reset (`Boot`).
12. The program's memory is the window, and the number of ranges is the one the system was built with (`Fits`).
13. `Restricted/KernelImage.lean` is the linked system: a script checks this, not Lean (`python3 gen_kernel.py --check`).

## Nobody has to read
Every other file in `Restricted/`, `Box/Decide.lean`, `Box/Proof.lean`: Lean checks the proofs.
