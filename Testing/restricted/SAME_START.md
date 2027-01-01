# The same start (ALIKE_PLAN.md, step 3): every register of the model

The model has 182 registers (`inductive Register`, LeanRV64D/Defs.lean). What the table says about
"the program can see it" is read from box.S and the model. **None of it is proved.**

## A. The program's own: saved when it stops, loaded before it starts
`x1`..`x31` (31), `PC` (through `mepc`).

## B. Written before every start, by the system or by the instructions it uses
| register | written by | value at the first program instruction |
|---|---|---|
| `mstatus` | `csrw mstatus, zero`, then `mret` | fixed (read-only fields as at reset) |
| `cur_privilege` | `mret` | User |
| `senvcfg`, `satp`, `mcounteren`, `medeleg`, `mideleg` | `down` | 0 |
| `menvcfg` | the start code (kernel.S), once | 0 |
| `mie` | `down` | timer only |
| `pmpcfg_n` entries 0..15, `pmpaddr_n` entries 0, 1 | `down` | the window |
| `mtvec`, `mscratch` | `down` | `up`, address of the save area |
| `mepc` | `down` | saved pc |
| `minstret`, `mcause`, `mtval` | `predown` (kernel.S) | 0 + a fixed count (`minstret`) |
| `tlb` | `sfence.vma` | empty |
| `nextPC`, `minstret_increment`, `elp`, `hart_state` | each step / `mret` | fixed |
| `mtimecmp` | `down` | `mtime` + slice: **depends on time** |

## C. Nothing in the system writes them: as at reset
`f0`..`f31`, `fcsr`, `fp_rounding_global`, `vr0`..`vr31`, `vcsr`, `vstart`, `vl`, `vtype`, `ssp`,
`srmcfg`, `pma_regions`, `pc_reset_address`, `misa`, `mvendorid`, `marchid`, `mimpid`, `mhartid`,
`mconfigptr`, `mseccfg`, `mcountinhibit`, `scounteren`, `minstretcfg`, `mcyclecfg`,
`mhpmcounter`, `mhpmevent`, `tselect`, `stvec`, `stval`, `scause`, `sepc`, `sscratch`, `stimecmp`,
`sstateen0..3`, `mstateen0..3`, `hstateen0..3`, `sig_meip`, `sig_seip`, `htif_*` (6),
`rvfi_*` (7), `cur_inst`, `pmpcfg_n` entries 16..63, `pmpaddr_n` entries 2..63.

Needed of them: no part of the SYSTEM writes them (kernel, `decide`, drivers). What the program
writes there needs no proof: two executions that see the same write the same.

**A second program.** These registers would carry what the first program left. Before a second one
is started they have to be cleared. Today there is one program per start.

## D. Change with time
`mtime`, `mcycle`, `mip` (timer bit). Not readable from User: `mcounteren = 0`, and `mip` has no User
CSR. They do decide WHEN the program is stopped.

## Not a register
The LR/SC reservation is in the model's four unknown hooks (`match_reservation` etc.), not in the
state. On a real hart it may outlive a round. The kernel writes nothing secret into the window, so
this is argued to carry nothing; it is not proved.

## Result
No register found that differs between rounds by something secret and that the program can read.
No QEMU test program, since there is no leak to show.

## The old statement
`Alike.is_the_box` asks too much: see `Restricted/AlikeOld.lean`. The new one is
`Restricted/AlikeStatement.lean`.
## Step 1: no new contract needed
`choiceState` and `tags` have type `Unit`. The model never reads `cycleCount` or `sailOutput`.
Only `Restricted.Agree` asks for them to be equal. Tested: with the fields `cycles` and `output`
taken out of `Agree` (Keeps.lean, and the constructors in Writes.lean and ReadStatement.lean) the
proofs build. Applied.

## Proved (`Restricted/SameStart.lean`)
`trap_to_start` and `boot_to_start`: from the program's trap, and from reset, every run gets to the
program again (or the end), and every register outside the list `written` (WayRun.lean) is there
as it was. That list is sections A, B and D. Open: the values of A, B and D at that instruction,
in two executions.
