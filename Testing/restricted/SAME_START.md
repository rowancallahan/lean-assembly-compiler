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
`mconfigptr`, `mseccfg`, `menvcfg`, `mcountinhibit`, `scounteren`, `minstretcfg`, `mcyclecfg`,
`mhpmcounter`, `mhpmevent`, `tselect`, `stvec`, `stval`, `scause`, `sepc`, `sscratch`, `stimecmp`,
`sstateen0..3`, `mstateen0..3`, `hstateen0..3`, `sig_meip`, `sig_seip`, `htif_*` (6),
`rvfi_*` (7), `cur_inst`, `pmpcfg_n` entries 16..63, `pmpaddr_n` entries 2..63.

"Nothing writes them" has two parts:
- The kernel, `decide` and the drivers: by their code and contracts (`Returns.csr`, `InitDoes.csr`).
- **The program itself**: it must not write the `f`, vector or rounding registers. That rests on
  `mstatus.FS = VS = 0`, which the model checks in the DECODER, not in `execute`. To be proved;
  it is the largest part of step 3.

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

## A bug in the statement (not in the system)
`Alike.is_the_box` cannot be true. `Step.time` lets the timer stop the program after any number of
its instructions, and the saved registers then differ. The adapter is chosen before the run and
may not depend on the system, so it cannot give both. It needs the timing as an argument.
Argued from the definitions, no Lean proof.

## Step 1: no new contract needed
`choiceState` and `tags` have type `Unit`. The model never reads `cycleCount` or `sailOutput`.
Only `Restricted.Agree` asks for them to be equal. Tested: with the fields `cycles` and `output`
taken out of `Agree` (Keeps.lean, and the constructors in Writes.lean and ReadStatement.lean) the
proofs build. Not yet applied: those files are shared.
