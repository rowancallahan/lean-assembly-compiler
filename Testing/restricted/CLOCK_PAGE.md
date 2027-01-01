# The clock, and three lines of Boot: what breaks, who does what

Nothing below is done. Times are guesses.

## What is false of a real machine today
1. The drivers' contracts (`csr`): mtime, mcycle move during a call.
2. `Step.time` moves the clock only while the program runs.
3. (menvcfg: mended, below.) `Mach.misa` is one exact value that no QEMU 8.2
   has. `TwoStarts.regs`: all registers equal, but the clocks and counters of two runs differ.

## Proposal: a simulation, not a rewrite
`Step`, `Until`, the headline statements stay. A second system `StepReal`: the clock moves before
every Machine step, and the contracts leave mtime, mcycle, mip free. Prove: every run of `StepReal`
has a run of `Step` with the same disk, output, memory and registers, but for the clock registers,
mtimecmp, and t1 inside box.S down. Then Safety and Serves for `StepReal` follow from today's.

Why not change `Step.time` itself: free time steps in Machine mode can repeat for ever, so `Until`
(inductive) breaks; merging the tick into each step changes every path lemma and every frame
("all registers but x, pc, ... are as before"). Guess: two days, against half a day.

## What the simulation needs
| need | who | guess |
|---|---|---|
| every reachable Machine state: PC is a known word (`here_of_reach`, KernelSafe.lean) | RESTRICTED | done |
| each word: same result from states that differ in the clocks (253 words done, nano's `decide` done) | BOXLINK | done |
| box.S down (reads mtime) and up, the drivers' returns, boot | BOXLINK | BOXLINK says |
| the simulation and `StepReal`, new files | BOXLINK | BOXLINK says |

## What breaks
* Safety, Serves: nothing, if the simulation holds. The alarm moves (mtimecmp is arbitrary); a
  User step may take the timer interrupt at any time already.
* LearnsNothing: the STATEMENT is not enough for `StepReal`. At entry into the program mip.MTI is
  whatever the clock made it; two runs with the same log can differ: one is interrupted at once.
  The log must start each stretch of the program with the clock values at entry (a `some tick`
  entry). Then the two runs get the same values from the log. Ticks during our code need not be
  logged: the program never sees them. Guess: 3 h (statement, then the induction).

## Pinned lines that would change (old and new come to you before any push)
New statements for `StepReal` are additions. Old lines change only in `LearnsNothing` (`Ran`, the
entry tick) and in the three Boot points below.

## Boot, three points
1. `TwoStarts.regs`: leave out mtime, mcycle, minstret. minstret is set by `predown`, the others by
   the entry tick. Needs the entry tick above. Guess: 2 h with it.
2. menvcfg: DONE. `call blk_init` (two words) became `csrw menvcfg, zero` and `jal blk_init`: no
   word moves. `Boot.menv`: any value whose unnamed bits are 0.
3. misa: from nano's `Spec/Riscv.lean`. The owner's decision. Written in READ_ME_FIRST as an
   assumption.

## Order I propose
PC premise now (BOXLINK is waiting); then LearnsNothing's entry tick; then menvcfg.
