# Read me first

**REST ON `NanoDoes`, WHICH IS NOT YET PROVED.** Until it is, treat both promises as unshown.

Two main promises, stated together in `Restricted/Headline.lean`:

**Safety** (`theorem safety`). Whatever the program does, at every moment: no block outside its
write rights changes, and the kernel never gives up.

**Serves** (`theorem serves`). Whenever the program comes back:
1. Not by a system call (fault, breakpoint, illegal instruction, time limit): the run ends, nothing
   changes.
2. Exit: the run ends, nothing changes.
3. Allowed read: the block is in the program's memory, answer 0. If the disk fails: EIO.
4. Allowed write: the block holds the bytes, no other block changes, answer 0. If the disk fails:
   EIO, and that block may hold anything.
5. Refused (no right to the block): EACCES, nothing changes.
6. Print: exactly those bytes reach the screen.
7. Anything else: an error, nothing changes.

Not promised: that the disk ever succeeds, or how long anything takes.
`./headline_pin.sh` fails if the text of these statements changes.

Also proved: `theorem one_round` (`Restricted/KernelOneRound.lean`). From the moment the program
gives the processor back, every run gets to the top of the loop again or to the end, and the disk,
the output, the window and the saved registers have then changed exactly as `Box.perform` says.
Not proved: `Alike` (the whole run of the program, and that it learns nothing).
What is printed is not covered yet; `Alike` will.

## Read, in this order
| file | lines | what |
|---|---|---|
| `Box/Interface.lean` | 124 | rights, requests, what the box should do (`Promise`, `Serves`) |
| `Restricted/Headline.lean` | 122 | the main statements |
| `Restricted/Kernel.lean` | 184 | driver contracts, `Step`, `NanoDoes`, `Boot`, `Fits` |
| `Restricted/KernelOneRound.lean` | to the end of `one_round`'s statement | `one_round` |

## Assumed
1. The Sail model is the processor: QEMU and any chip behave as it does, with one hart.
2. `blk_init` returns the number of blocks and touches only its queue (`InitDoes`).
3. `blk_io` reads or writes the one block asked for, and touches only its queue and buffer (`IoGives`).
4. `putn` shows the bytes asked for and changes no memory (`PutDoes`).
5. The disk reads what it holds and writes no block but the one named (`Driver.Good`).
6. nano's compiled `decide` returns what the Lean function `m` returns, stays in its code and in Machine mode, and can always step (`NanoDoes`).
7. The model's four unknown hooks change no rights register and lose no register or byte (`QuietHooks`).
8. They write no memory (`QuietMemory`).
9. They write no device register (`QuietDevices`).
10. `cancel_reservation` changes nothing (`SilentCancel`).
11. The machine starts in Machine mode with the system loaded, PMP closed, and the unwritable bits of mstatus as after a reset (`Boot`).
12. The program's memory is the window, and the number of ranges is the one the system was built with (`Fits`). This system is built for one range to read and one to write; more needs larger buffers in kernel.S and the number 2 in `NanoDoes`.
13. `Restricted/KernelImage.lean` is the linked system: a script checks this, not Lean (`python3 gen_kernel.py --check`).

## Can the assumptions be met?
An assumption that nothing meets makes a theorem empty.
- 2, 3, 4 (driver contracts): `not_stuck` builds a return of each call the kernel makes. That proof
  itself takes `NanoDoes`.
- 5 (`Driver.Good`): `driver_meetable`, and `spray_refused` refuses a bad one (`KernelWitness.lean`).
- 6 (`NanoDoes`): NOT shown. Being proved on `keep_round1_boxlink`.
- 7 to 10 (the four hooks): `hooks_meetable`: they all hold if the model's four unknown functions
  do nothing and give fixed bits. That the real ones behave is assumed.
- 11, 12 (`Boot`, `Fits`): `boot_meetable`.

## Nobody has to read
Every other file in `Restricted/`, the proofs in `KernelOneRound.lean`, `Box/Decide.lean`,
`Box/Proof.lean`: Lean checks them.
