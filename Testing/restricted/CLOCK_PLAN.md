# The clock in Machine mode: not done

Wanted: `Safety` for a `Step` where `Step.time` has no `user` premise. Nothing below is proved; it
is from reading the code and the proofs.

## Why a simulation from today's `Safety` does not go through

* `box.S` reads `mtime` once (line 50). The value goes to `t1`, then to `mtimecmp`; `t1` is loaded
  over before `mret`. So the two runs would differ only in the clock registers, `mtimecmp` and, for a
  few instructions, `t1`. At `mret` an ordinary `Step.time` brings the clock registers together.
* To step the second run like the first one needs: the instruction at a Machine-mode pc gives the
  same result when `mtime`, `mcycle`, `mip` differ. This is provable word by word, not for every
  instruction of the model.
* `Safety` does not say which words run in Machine mode. `Good` (`KernelPath.lean`) has no pc, and
  `Until` records none. So the public theorem does not give the instruction.

## Two ways

1. In `Restricted/`'s own proof (its owner's files): make `Until` and the path lemmas allow a clock
   change before every Machine step. Time steps can repeat, so `Until` must treat them as stuttering.
2. Add to the invariant: every reachable Machine state has its pc at a word of `box.S`, the kernel,
   `decide`, or a driver entry. Then the simulation above, with one lemma per kind of word. The
   invariant has to be proved inside the path lemmas too.

Either way the work is inside the `Safety` proof. My guess is 2 to 4 times piece 1's `Link/` for
either; I have not tried any of it.

## State

The half "one step per kind of word" is proved: Clock/README.md. The other half (reachable pc at
one of these words, with `Ready` there) is not started.
