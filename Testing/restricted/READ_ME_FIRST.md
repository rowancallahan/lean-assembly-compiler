# Read me first

**Treat as empty until NanoDoes is shown true** (`nano`'s side, branch `keep_round1_boxlink`).
`NanoDoes` was false for the image (it did not give the register `pmpaddr_n`), so `safety`,
`one_round` and the timer results said nothing. That premise is added; nothing yet shows that no
other is missing.

Proved: `theorem safety : Safety image` (`Restricted/KernelSafe.lean`). Whatever the program does,
no block outside its write rights changes, the kernel never reaches `panic`, and in Machine mode
there is always a next step. While the program runs, time may pass at any moment (`Step.time`:
`mtime`, `mcycle`, `mip` take any values), so a run that the timer ends is covered. In Machine mode
the clock still stands still.

**In our own code the clock stands still in the statement.** Why that loses nothing (argued, not
proved): that code reads the clock at one place (`down`'s load of `mtime`), never `mcycle` or `mip`,
and runs with MIE = 0. So a real run has the same registers and memory as a run of the statement
whose clock jumped earlier, in User mode or at boot (`Boot` leaves `mtime`, `mcycle`, `mip` free).
`python3 check_clock.py` checks the two facts about the image.

Also proved: `theorem timer_fires` (`Restricted/KernelTimer.lean`). After `down`, `mie.MTIE` is set
and `mtimecmp = mtime + slice`; from then on a running program with the timer bit set traps at its
next step and the processor comes back to the caller. `tick_alarm`: the model's `tick_clock` that
reaches `mtimecmp` sets that bit.

Not proved about the timer:
- a program in `wrs` wait;
- that user instructions leave `mtime` alone (so no bound in ticks);
- `killed` itself (the kernel's half is `one_round`'s non-call-8 branch).

Also proved: `theorem one_round` (`Restricted/KernelOneRound.lean`). From the moment the program
gives the processor back, every run gets to the top of the loop again or to the end, and the disk,
the output, the window and the saved registers have then changed exactly as `Box.perform` says.
Also proved: `theorem serves` (`Restricted/KernelServes.lean`): whenever the program comes back,
an allowed request is carried out and a refused or meaningless one gets an error; the run ends only
on exit or on a trap that is no system call. Read `Right` there. Takes `NanoDoes` too.

Not proved: `Alike` (the whole run of the program, and that it learns nothing).
What is printed is not covered yet; `Alike` will.

## Read, in this order
| file | lines | what |
|---|---|---|
| `Box/Interface.lean` | 124 | rights, requests, what the box should do (`Promise`, `Serves`) |
| `Restricted/Kernel.lean` | 219 | driver contracts, `Step`, `NanoDoes`, `Boot`, `Fits`, `Safety` |
| `Restricted/KernelOneRound.lean` | 60 lines to the end of `one_round`'s statement | `First`, `one_round` |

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
12. The program's memory is the window, and the number of ranges is the one the system was built with (`Fits`).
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
