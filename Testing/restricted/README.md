# The restricted level of RISC-V: a program in User mode cannot raise its own rights

## The main promises (the linked system, `leanbox/`)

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

## A second checker
`DOPPIO=.../checker/bin/doppio second/check.sh Restricted.Kernel.safety Restricted.Kernel.serves ...`
(about 2 min after `lake build`). See the head of `second/check.sh` for what a yes does not say.

## QEMU's processor (Link/Qemu.lean)
The same promises for any `misa` with C, M, S, U and 64-bit (`MisaOk`); `Link/SameMeaning.lean`
proves the full processor's assumptions mean what they did. Not yet there: the moving-clock
theorems (Clock/) for `MisaOk`. QEMU's clock moves, so the QEMU statements speak of a machine
that QEMU is not.

## The pieces below them: one stay in User mode

Model: the Sail RV64 model the repository pins (`../deps/sail-riscv-lean-435`). Not edited.

Build (first time about 25 min after the model is built), then list the axioms:

    cd Testing/restricted && lake build && lake env lean Check.lean

Start here: `Restricted/Box.lean` puts the statements below together for one stay in User mode
(`BoxStart`, `box_stay`) and lists what has to be believed.

## Statement 1 (`user_step`, Restricted/Theorem.lean)
One step (`try_step`) begun in User mode ends with the machine
* still in User mode, or
* in Machine mode, `mtvec` as before, `PC` = the model's `tvec_addr mtvec mcause`, or
* in Supervisor mode, the same with `stvec` and `scause`.

Every instruction word, exceptions and interrupts, direct and vectored mode.

## Statement 2 (`user_step_rights`)
The same step changes none of: mtvec, stvec, medeleg, mideleg, satp, pmpcfg, pmpaddr, misa, mie,
mcounteren, scounteren, menvcfg, senvcfg, mseccfg, mscratch, sscratch, mstateen0-3, sstateen0-3,
htif_tohost_base.
mstatus, field by field (`fields_always`, `fields_no_trap`):
* never changed: MPRV, SUM, MXR, TVM, TW, TSR, XS, and every bit not named below;
* changed only by a trap: SIE, MIE, SPIE, MPIE, SPP, MPP, SPELP, MPELP;
* may change without a trap: FS, VS, SD (float and vector code).
mepc and sepc are unchanged when the machine is still in User mode after the step.

## Many steps (`many_steps`, Restricted/Many.lean)
Either all `n` steps stay in User mode, or there is a first one that leaves it, and it lands where
the START state's trap vector says.

## Statement 3: writing (`user_step_confined`, Restricted/Confined.lean)
Take a User state with MPRV = 0 in which every PMP entry that grants anything matches only inside
`[lo, hi)` (`Confined`, said with the model's own `pmpReadAddrReg` and `pmpMatchAddr`). Then one
step changes no byte of memory outside `[lo, hi)`. `many_steps_confined` (Run.lean): the same
until the first step that leaves User mode, that step included.

* Covered: every instruction `execute` reaches, the trap, and the page walker's writes of page
  table entries. `satp`, mideleg and medeleg are not restricted.
* The proof rests on the model sending every write of memory through `checked_mem_write`, which
  asks `pmpCheck` for each piece.
* Memory means the model's `mem`. Writes to devices that the model keeps in registers (CLINT,
  HTIF) are register writes and are not part of this statement (see Devices below).
* `QuietMemory` is assumed besides `QuietHooks`: the four hooks write no memory.
* MPRV = 0 matters: the model checks a data access at privilege MPP when MPRV = 1, even from
  User mode. `mret_to_user` (Mret.lean): an `mret` from Machine with MPP = User ends in User with
  MPRV = 0. It is about the instruction's execution, not a whole step.

## The way into the box and back (`box.S`)
`down(a0 = P, a1 = lo, a2 = hi, a3 = slice)` saves the caller's ra sp gp tp s0-s11 in P, opens
`[lo, hi)` in the PMP, loads the program's x1..x31 from P and `mret`s to the address in P+0.
`up` is the trap vector: it stores x1..x31, mepc, mcause, mtval in P, closes the PMP and returns to
the caller. The 136 words in Lean are compared with the assembler's by `sh boxbytes.sh`.

* `down_ok` (WayTrip.lean): from `MStart`, 78 instructions end in `BoxStart lo hi`, with the
  program's registers.
* `up_run` (WayUp.lean): the 58 instructions of the way up.
* `box_trip` (WayJoin.lean): down, any User run, the step that leaves User mode, up. The caller
  gets back pc, ra, sp, gp, tp, s0-s11, Machine mode, interrupts still off; `P` holds the program's
  x1..x31, mepc, mcause, mtval; no byte outside the box changes except in `P`. `mscratch` holds the
  program's x31. With slice 0 the leaving step is proved to exist (the timer, `timer_step`).
* `next_trip` (WayAgain.lean): after a trip the caller sets its registers, memory and pc, and
  `MStart` holds again.
* `two_trips` (WayTwice.lean): two trips in a row on a concrete state; the program runs nothing,
  the timer stops it at once.
* `ecall_trip` (WayProgram.lean): one trip on a concrete state with a program that runs: registers
  `x_i = i`, one `ecall`. At the end `P` holds the registers, its address and the reason 8.
  So the premise of `box_trip` can be met. No witness runs a program of more than one instruction.

What `MStart` asks, once at power-up (start code, not written, owes it; a trip keeps it):
all 64 PMP entries zero, `misa`, `menvcfg = 0` (the start code writes it), `mseccfg = 0`, `SXL = 2`, no `tohost`,
`mcountinhibit = 0`, `minstretcfg = 0`, one memory-attribute region over the low 4 GiB, no landing
pad expected.

What it asks each time: Machine mode, `MIE = 0`, `MPRV = 0`, `MPP` not the reserved value; code, P
and the box at or above `0x80000000` (box below 4 GiB), none overlapping; P 8-aligned, lo and hi
4-aligned, lo < hi; the program's next address even; no device in the box. `box_trip` also wants
the caller's return address 4-aligned.

Why all 64 entries, and why `up` closes the PMP: in the model a PARTIAL match faults in Machine
mode too, locked or not, so a left-over entry could split one of our own accesses.

Also assumed: `QuietHooks` says the four hooks lose no register; and `SilentCancel`: giving up a
reservation (`cancel_reservation`, called by `mret`) changes nothing that the program or we can see.
Nothing here proves that the timer ever fires for a slice above 0: proved is that `mtimecmp` is
`mtime` plus the slice.

## Devices (`user_step_devices`, Restricted/Box.lean)
If `[lo, hi)` also holds no device (`DevicesOutside`: not touching CLINT `0x2000000` +0xC0000, the
interrupt generator `0xC000000` +0x20, or `htif_tohost` +8), a User step changes none of
`devRegs`: mtimecmp, mip, sig_meip, sig_seip and the htif registers. So no store sets the timer,
raises a software interrupt or ends the machine. The clock (`mtime`, the timer bit of `mip`) moves
with the platform's tick, outside `try_step`. Assumes also `QuietDevices` (the hooks write no
device register). Planted: `planted_no_away` (window over CLINT: a `sd` sets the timer).

## Reading (`same_step`, Restricted/Reading.lean)
`Agree lo hi s t`: all registers and everything else equal, except memory outside `[lo, hi)`. From a
User state `s` with the hypotheses of statement 3 and `senvcfg.SSE = 0`, and any `t` that agrees,
one step ends alike from both: the same value or the same model error, in states that agree. A trap
is a value, its cause, value and target are registers, so a fault tells nothing about a byte
outside. `same_run`: the same over User steps.

* What the kernel has to do: MPRV = 0 on the way down, shadow stacks off for User, and either
  `satp` = Bare or page tables inside the region (the walk is checked like any load; a walk
  outside the region faults, the same way in both states). The theorem itself does not restrict `satp`.
* `senvcfg.SSE = 0` is needed for the proof: the model's `SSAMOSWAP` reads memory before it asserts
  that its width is 4 or 8, so for an arbitrary instruction value nothing bounds that access. We
  did not prove that the decoder only gives 4 and 8.
* A third assumption, `LocalHooks`: each of the four hooks, run from two states that agree, ends
  alike. In particular `get_16_random_bits` gives the same answer in both, and the others read
  nothing outside the window that shows. There is no version without it: the model declares them as
  bare axioms, so one could read any byte.
* Device state is in registers, which `Agree` takes as equal. Timing is not in the model.
* Not empty: `read_witness` (two states that differ above the code page run the same `ld`),
  `same_step_witness`. Wrong version: `planted_read` (PMP entry 1 open, the `ld` reads the byte that
  differs).

## What it does not say
* Only steps that end `.ok`. Not covered: the model's errors `User` (`internal_error`,
  unimplemented), `Assertion`, `Unreachable` (missing register), `OutOfMemoryRange`, `Exit`.
  See ERRORS.md.
* `QuietHooks` is assumed: the model declares `plat_term_write`, `load_reservation`,
  `cancel_reservation`, `get_16_random_bits` as bare axioms, which could do anything. Assumed only:
  they change none of the registers above, nor mstatus but FS, VS, SD.
  It is an assumption about the model; no state can discharge it. It is needed for the whole
  statement: there is no version without it for steps that reach no hook.

## Not empty
Restricted/Instr.lean runs one instruction from a concrete User state (`machine`): `addi`, `jal`,
`ld`, `sd`, `csrr cycle` stay in User mode; `csrr mstatus` and `ecall` trap to Machine; `ecall`
with medeleg bit 8 traps to Supervisor. No float, vector or atomic instruction is run.
Witness.lean has a timer interrupt and a sleeping `wfi`.
For statement 3, `confined_witness`: entry 0 opens the code page, entry 1 closes the rest, and a
`sd` into the page is done. With entry 1 wrong (`planted_wrong_entry`) the statement is false.
`Restricted/Planted.lean`: wrong versions, proved false.

## Files
| file | content |
|---|---|
| Keeps.lean | "this computation writes no rights register", and the rules |
| Prims.lean | the Sail primitives; `QuietHooks`, `QuietMemory` |
| Gen.lean | the tactic `keeps`, and a command that proves it for every function reached |
| Manual.lean | by hand: the page walk, `write_CSR`, `doCSR` |
| Execute.lean, Step.lean | runs the command; Step also has the trap |
| Theorem.lean | statements 1 and 2 |
| Pmp.lean | what a PMP check that says yes means |
| Writes.lean | by hand: the way from `vmem_write` to `write_ram` |
| Confined.lean, Run.lean, Mret.lean | statement 3 |
| Mutual.lean, Checks.lean, Reads.lean | the mutual recursion; PMP facts; the way from memory |
| Par.lean, ReadStatement.lean, Reading.lean | reading |
| Devices.lean | by hand: the way from a store to a device |
| Box.lean | the whole, for one stay; devices |
| box.S, BYHAND.md | the way into the box and back, 136 instructions |
| Way*.lean, BoxCode, BoxDec | its proof |
| WayPlanted.lean, ends of WayTwice.lean, WayProgram.lean | wrong claims, shown false |
| Many.lean | many steps |
| Instr.lean, Witness.lean | runs from concrete states |
| Planted.lean | planted mistakes |

Instr.lean uses the repository's symbolic executor `Nano/Base/Riscv/Steps/SailEval.lean`.

QuietHooks also says of the four unknown platform hooks that they take no byte of memory away
(the kernel proof needs the bytes to still be there after the program has run).
