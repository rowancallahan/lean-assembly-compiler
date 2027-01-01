# Plan for `Alike`. Not proved yet: three facts about the program's starts are open.

Old `Alike.is_the_box` is false: the timer can stop the program after any number of instructions,
and the adapter is chosen before the run. The new statement compares two executions with the same
schedule of time. Names: "what the program can see" is `Agree lo hi` (`Restricted/Keeps.lean`).

| # | lemma | who | state |
|---|---|---|---|
| 1 | the headline, two executions with one schedule | SAMESTART | to be shown first |
| 2 | `userSame`, `sched_of`, `sched_same`: states that agree, one schedule, ends agree | here | proved |
| 3 | at the program's first instruction the two states agree (all registers, the window) | SAMESTART | open |
| 4 | (dropped: both machines start with equal registers, and `same_step` keeps them equal) | | |
| 5 | from ends that agree, `up` gives the premises of 6: same saved registers, window, `a0` | here | proved (`up_alike`, `AlikeUp.lean`) |
| 6 | `round_alike`: one round of the kernel, two machines | here | proved |
| 7 | up to the first round: both machines get to the top of the loop alike | SAMESTART | open |
| 8 | induction over the rounds: `learns_of_turns` (`AlikeRounds.lean`), from `Turns` and a first path | here | proved |
| 9 | paths: the system is in Machine mode on its way and ends no round (`Path`) | here | done |
| 10 | the kernel has `Turns`: `learns : FirstStart → NextStart → ReadyStart → Goal` (`AlikeKernel.lean`) | here | proved; the three hypotheses are open (SAMESTART) |

What is left of the headline: `FirstStart`, `NextStart` (AlikeLemmas.lean) and `ReadyStart` (AlikeKernel.lean).

3 needs the same registers at reset in both machines: `Agree` asks every register to be equal.
All of it takes `NanoDoes`, not yet shown.

Done before: the drivers need no stronger contract (`choiceState`, `tags` are `Unit`; `cycleCount`
and `sailOutput` were taken out of `Agree`). Details of 2: `wrs` leaves a User hart waiting, and
`try_step`'s arguments decide when it wakes, so ends are compared, not step counts. Needs
`LocalHooks`.

`starts_meetable` (`AlikeMeet.lean`): the premises of `FirstStart` and `NextStart` are met by two
starts with different disks. FIRST round only: no second program round is shown.
