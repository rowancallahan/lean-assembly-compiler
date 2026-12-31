# The restricted level of RISC-V: a program in User mode cannot raise its own rights

Model: the Sail RV64 model the repository pins (`../deps/sail-riscv-lean-435`). Not edited.

Build (first time about 25 min after the model is built), then list the axioms:

    cd Testing/restricted && lake build && lake env lean Check.lean

## Statement 1 (`user_step`, Restricted/Theorem.lean)
One step (`try_step`) begun in User mode ends with the machine
* still in User mode, or
* in Machine mode, `mtvec` as before, `PC` = the model's `tvec_addr mtvec mcause`, or
* in Supervisor mode, the same with `stvec` and `scause`.

Every instruction word, exceptions and interrupts, direct and vectored mode.

## Statement 2 (`user_step_rights`)
The same step changes none of: mtvec, stvec, medeleg, mideleg, satp, pmpcfg, pmpaddr, misa, mie,
mcounteren, scounteren, menvcfg, senvcfg, mseccfg, mscratch, sscratch, mstateen0-3, sstateen0-3.
mstatus, field by field (`fields_always`, `fields_no_trap`):
* never changed: MPRV, SUM, MXR, TVM, TW, TSR, XS, and every bit not named below;
* changed only by a trap: SIE, MIE, SPIE, MPIE, SPP, MPP, SPELP, MPELP;
* may change without a trap: FS, VS, SD (float and vector code).
mepc and sepc are unchanged when the machine is still in User mode after the step.

## Many steps (`many_steps`, Restricted/Many.lean)
Either all `n` steps stay in User mode, or there is a first one that leaves it, and it lands where
the START state's trap vector says.

## Statement 3: stores (`user_step_confined`, Restricted/Confined.lean)
Take a User state with MPRV = 0 in which every PMP entry that grants anything matches only inside
`[lo, hi)` (`Confined`, said with the model's own `pmpReadAddrReg` and `pmpMatchAddr`). Then one
step changes no byte of memory outside `[lo, hi)`. `many_steps_confined` (Run.lean): the same
until the first step that leaves User mode, that step included.

* Covered: every instruction `execute` reaches, the trap, and the page walker's writes of page
  table entries. `satp`, mideleg and medeleg are not restricted.
* The proof rests on the model sending every write of memory through `checked_mem_write`, which
  asks `pmpCheck` for each piece.
* Memory means the model's `mem`. Writes to devices that the model keeps in registers (CLINT,
  HTIF) are register writes and are not part of this statement.
* `QuietMemory` is assumed besides `QuietHooks`: the four hooks write no memory.
* MPRV = 0 matters: the model checks a data access at privilege MPP when MPRV = 1, even from
  User mode. `mret_to_user` (Mret.lean): an `mret` from Machine with MPP = User ends in User with
  MPRV = 0. It is about the instruction's execution, not a whole step.
* Reading is not covered.

## What it does not say
* Only steps that end `.ok`. Not covered: the model's errors `User` (`internal_error`,
  unimplemented), `Assertion`, `Unreachable` (missing register), `OutOfMemoryRange`, `Exit`.
  See ERRORS.md.
* Stores to devices that the model keeps in registers (CLINT: `mtimecmp`, the MSI bit of `mip`;
  HTIF: the `htif_*` registers) are not covered by any statement: nothing here says that a User
  program cannot set the timer or end the machine. They pass the same PMP check, so a region that
  does not touch their addresses should block them; that is not proved.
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
| Manual.lean | by hand: the mutual recursion, the page walk, `write_CSR`, `doCSR` |
| Execute.lean, Step.lean | runs the command; Step also has the trap |
| Theorem.lean | statements 1 and 2 |
| Pmp.lean | what a PMP check that says yes means |
| Writes.lean | by hand: the way from `vmem_write` to `write_ram` |
| Confined.lean, Run.lean, Mret.lean | statement 3 |
| Many.lean | many steps |
| Instr.lean, Witness.lean | runs from concrete states |
| Planted.lean | planted mistakes |

Instr.lean uses the repository's symbolic executor `Nano/Base/Riscv/Steps/SailEval.lean`.
