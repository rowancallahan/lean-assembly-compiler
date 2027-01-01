# `Alike`: what is proved where

Old `Alike.is_the_box` was false: the timer can stop the program after any number of instructions,
and the adapter is chosen before the run. The statement compares two executions with the same
schedule of time. "What the program can see" is `Agree lo hi` (`Restricted/Keeps.lean`).

| what | name | file |
|---|---|---|
| statement | `LearnsNothing`, `Goal` | `AlikeStatement.lean` |
| states that agree, one schedule, ends agree | `userSame`, `sched_of`, `sched_same` | `AlikeUser.lean`, `AlikeRounds.lean` |
| A: both first starts of the program agree | `first_start : FirstStart` | `AlikeFirst.lean` |
| B: at the next top of the loop, registers agree | `top_regs` | `AlikeLemmas.lean` |
| C: from the top of the loop, both next starts agree | `next_start : NextStart` | `AlikeNext.lean` |
| after the way up: same saved registers, window, `a0` | `up_alike` | `AlikeUp.lean` |
| one round of the kernel, two machines | `round_alike` | `AlikeRounds.lean` |
| induction over the rounds | `learns_of_turns` | `AlikeRounds.lean` |
| the kernel has `Turns` | `learns : NextStart → Goal` | `AlikeKernel.lean` |
| together, nothing of the kernel assumed | `Link.learns : Goal`, `Link.learns_nothing` | `Link/Learns.lean` |

## minstret

`predown` (kernel.S) does `csrw minstret, zero`, then 3 instructions to box.S (`AtDown.minstret`).
box.S: 78 instructions, `Written.minstret = ticks 78`. So both programs start with the same count.
`mcounteren` is written 0. Both are fields of the record `A` (`WayRun.lean`).

## ready

At the first instruction (User, no MPRV, PMP confined to the window, `senvcfg.SSE = 0`) is
`Started.ready`, given by A and C. A is not needed by `learns`: the first top of the loop is already
`Ready2`, so C covers the first start.

## Limits

- `starts_meetable` (`AlikeMeet.lean`): the premises of A and C are met by two starts with
  different disks. First round only: no witness of a second program round.
- `Goal` assumes `NanoDoes image`; `Link/NanoDoes.lean` proves it.
- `LocalHooks` and the `Quiet*` classes are assumed of the model's external functions.

## Machine state that is in neither `Agree` nor `Ready2`

| state | can the program read it? |
|---|---|
| memory outside the window (kernel data past `P+256`, buffers, blk queue) | no: PMP confines loads, stores and fetches to the window |
| `blockbuf`: last block the driver read | no: outside the window |
| `sailOutput` (model's debug text) | no: no instruction reads it |
| `cycleCount` (model's counter, not the `mcycle` CSR) | no: no instruction reads it |
| console, serial input | not in the model; `putn` is output only, and the box has no device address |
| virtio queue indices, device status, interrupt lines inside the device | not in the model (the driver contracts); device registers are outside the window |
| LR/SC reservation | MODEL GAP: `match_reservation`, `valid_reservation` are constant functions, so the model has no such state. On hardware a reservation can live across a trap and `mret`, and a later `sc` shows it. The system runs no `lr`/`sc`, so it carries only what the program itself did; with two tenants it would be a channel |
| `get_16_random_bits` | no: the `seed` CSR needs `mseccfg.useed`, which is 0; and in the model it is a function of the state |
| `sig_meip`, `sig_seip`, `htif_*`, `tlb`, `mip`, `mtime`, `mcycle` | registers, so in `Agree`. In User mode `mtime`, `mcycle`, `mip` take any value, the same in both runs (the log). On hardware an interrupt line or the clock may depend on hidden work: NOT covered |
| caches, predictors, memory timing, DMA by devices | not in the model. NOT covered |
