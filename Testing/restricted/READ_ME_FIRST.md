# Read me first

`NanoDoes` is proved (`Link.nanoDoes`, `Link/NanoDoes.lean`). Both promises without it:
`Link/Proved.lean` (`lake -f lakefile-link.toml build`). Still assumed: the list below.

Three main promises. The first two are stated together in `Restricted/Headline.lean`:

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
**Learns nothing** (`Link.learns_nothing`; the words are in `Restricted/AlikeStatement.lean`).
Take two runs of the system that differ only in what the program may not read (hidden disk blocks,
the system's own memory), with time passing at the same instructions of the program. Then both show
the same bytes, and end each round alike: same saved registers, same program memory, same readable
blocks. NOT covered: how long anything takes; caches.

TO DO BEFORE A SECOND PROGRAM IS EVER STARTED: a load reservation (`lr`) may survive a trap and
`mret` on real hardware; the model has none. With one program per boot it can show the program only
something of its own; with two it is a channel. The usual cure is one `sc` to an address of ours
before `mret`.

## Read, in this order
| file | lines | what |
|---|---|---|
| `Box/Interface.lean` | 124 | rights, requests, what the box should do (`Promise`, `Serves`) |
| `Restricted/Headline.lean` | 123 | the main statements |
| `Link/Proved.lean` | 42 | the same, without `NanoDoes` |
| `Restricted/Kernel.lean` | 184 | driver contracts, `Step`, `NanoDoes`, `Boot`, `Fits` |
| `Restricted/KernelOneRound.lean` | to the end of `one_round`'s statement | `one_round` |
| `Restricted/AlikeStatement.lean` | 113 | what "learns nothing" says |

## Assumed
Each line: the claim | how you would notice if it were false.

1. The disk behaves: a read gives what it holds, a write changes only that block, "ok" means
   written, failing does not depend on the contents (`Driver.Good`) | write, read back, compare the
   other blocks. A lying disk is invisible to the kernel.
2. `blk_init`, `blk_io`, `putn` do their one job and touch only their own queue and buffer
   (`InitDoes`, `IoDoes`, `PutDoes`) | read their code; fill memory with a pattern, call, compare.
3. The model's 4 unspecified hooks change no permission register and lose nothing (`QuietHooks`),
   write no memory (`QuietMemory`) or device (`QuietDevices`), and `cancel_reservation` does nothing
   (`SilentCancel`) | cannot be tested in the model; it is a claim about the chip's manual.
4. ("learns nothing" only) The hooks answer alike in runs that look alike (`LocalHooks`) | a hook that
   depends on hidden memory.
5. After reset the machine is as listed and the system is loaded (`Boot`) | dump registers and
   memory in QEMU at the first instruction; other firmware may differ.
6. The program's memory is the window; one range to read, one to write (`Fits`). More needs larger
   buffers in kernel.S and the number 2 in `NanoDoes` | build with other numbers.
7. The Sail model is the processor, one hart. The model's other unspecified functions (floating
   point) may be anything | compare runs with QEMU or a chip (`leanbox/`).
8. Not covered: how long anything takes, caches.
9. THE CLOCK STANDS STILL while our own code runs (`Step.time` moves it only while the program
   runs), also during a driver call (`InitDoes`, `IoGives`, `PutDoes` ask mtime and mcycle to be as
   before). REAL DRIVERS DO NOT MEET THE CONTRACTS FOR THIS REASON: in QEMU every call fails that
   one line and passes all others (branch `keep_round1_boxlink`, `real/`). So today the theorems
   speak of a machine with a stopped clock. Being repaired (`CLOCK_PAGE.md`).
10. The processor has EXACTLY these extensions (`misa` = 0x800000000014112F, from nano's
   `Spec/Riscv.lean`). An ordinary processor, and QEMU 8.2, has others.
11. At start `menvcfg` is 0 (`Boot`). QEMU's default CPU has another value and nothing of ours
   writes it.
12. (learns nothing only) The two starts have equal registers, clocks and counters too. Two real
   runs do not.

## "Learns nothing" with a moving clock (`Link/LearnsReal.lean`, in work)
**What holds today.** With a running clock, of two machines that differ only in what the program may
not read, what one prints begins what the other prints, and where both end a round they end it at
the same place in the same way (`ClockReal.shows_same_real`). That the second one can always get
there is proved only with the clock standing still (`Link.learns`).

`shows_same_real` (proved): the two machines show the same bytes and end rounds alike. That the
second machine can get there (`LearnsNothingReal.both`) is proved from one thing NOT YET PROVED,
`ClockReal.Walk`: from the entry of box.S's way down, the real machine reaches the program with any
alarm we like. (`learns_nothing_of_walk`, Link/Second.lean.) What it says less than one might think:
* The two runs see the same clock values and the same alarms before each program step. What a
  program can learn from the clock is not covered.
* How long a program idles may differ between the two machines.
* `mcycle` is there at start, and `minstret` is equal in both.

Also: `Restricted/KernelImage.lean` is the linked system; a script checks this, not Lean
(`python3 gen_kernel.py --check`).

## Can the assumptions be met?
An assumption that nothing meets makes a theorem empty.
- 1: `driver_meetable`; `spray_refused` refuses a bad one (`KernelWitness.lean`).
- 2: `not_stuck` builds a return of each call the kernel makes.
- 3: `hooks_meetable`: they hold if the four functions do nothing and give fixed bits.
- 5, 6: `boot_meetable`.

## Nobody has to read
Every other file in `Restricted/`, the proofs in `KernelOneRound.lean`, `Box/Decide.lean`,
`Box/Proof.lean`: Lean checks them.
