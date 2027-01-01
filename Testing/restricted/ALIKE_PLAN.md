# Plan for `Alike`. Steps 1 and 2 are done; `Alike` itself is not proved.

The adapter's `enter` is to be: take the registers at reset, the saved registers and the window;
build the state at the program's first instruction; run until it leaves User mode. Steps:

1. **Contracts.** The drivers and `NanoDoes` must also leave the model's state that is not in a
   register or in memory (`choiceState`, `tags`, `cycleCount`, `sailOutput`). Today they say nothing
   of it, and the program's run could depend on it. A stronger assumption; true of the drivers.
   DONE: `SameHidden` in `Returns` and `InitDoes`.
2. **`UserSame`** (`Restricted/AlikePlan.lean`), the biggest lemma. `same_run` gives it for the
   same arguments of `try_step`. New: other arguments. `wfi` is illegal from User, but `wrs` leaves
   a User hart waiting, and the arguments decide when it wakes. So the two runs agree up to
   waiting: compare the ends, not the step counts. Needs `LocalHooks`.
   DONE: `userSame` (`Restricted/AlikeUser.lean`). With time passing: `sched_of`, `sched_same`
   (`Restricted/AlikeTime.lean`): every run has a schedule (the clock values and where they come
   between instructions), and two runs under the same schedule end alike.
3. **The state at the program's first instruction** is a function of the reset registers and the
   saved registers: a new clause "every other register is as at reset", carried through the kernel,
   `decide` and the drivers, as the `Trapped` clause is.
4. **The adapter**, by choice of a run; `Good.alike` and `Good.sized` from 2.
5. **`is_the_box`**: induction over the rounds, with `one_round` for the kernel's half.

2 and 3 are the work.
