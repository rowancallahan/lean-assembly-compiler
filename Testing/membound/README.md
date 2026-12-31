# `memoryNeeded` of four small programs

Run: `Testing/membound/check.sh`

Texts (`Space.lean`): `copyText`, `upperText` (ASCII upper case), `sumText` (byte sum, one byte out), `ex1`
(`Nano/Tests/MainWitness.lean`, `x2`). n = input length, any n up to `maxInput` = 2^20.

| theorem (`Space.lean`) | statement | at n = 2^20 |
|---|---|---|
| `copy_space` | `spaceC copyText input ≤ 631 + 40 * n` | 42 MB |
| `upper_space` | `spaceC upperText input ≤ 631 + 40 * n` | 42 MB |
| `sum_space` | `spaceC sumText input ≤ 631` | |
| `ex1_space` | `spaceC ex1 input ≤ 631` | |

No hypothesis; the standard three axioms. The bounds are upper bounds, not the exact need.

`spaceC` is 0 for a text without a program (`gOf = none`), which would make these empty. `copy_gOf`, `upper_gOf`,
`sum_gOf`, `ex1_gOf` name each text's program, without hypothesis.

`Planted.lean`: `planted_copy` proves that `copy_space` with slope 4 in place of 40 is false.

`Mean.lean`: `copy_mean`, `upper_mean`, `sum_mean`: `srcRun` of each text is the Lean function, every input.

`End.lean`: `copy_runs1G`, `upper_runs1G`, `sum_runs1G`, `ex1_runs1G` (`Runs1G`): `compileC` accepts the text; for every
input there is a RISC-V start state with exactly 1 GiB of work memory, and from it the code returns, status is not out of
memory, and the output block holds the answer. Axioms: the standard three and the Sail model's.

**One hypothesis per text, `hy`:** `C.y16 (C.s10 text) = serialize p` (the run of nano's parser; the kernel does not
finish it). **Tested, not proved:** `Parser.lean` evaluates the four. `End.lean` and `named_bounded` need it.

`Proposal.lean`: `Bounded` (named programs: accepted, and within the bound). `named_need` (the bounds) is proved
without hypothesis, `named_bounded : Bounded compileC` under the four `hy`. Also, in words and as an unproved statement,
a clause for every program.

## The audit's "no upper bound is provable"

`Nano/Tests/AuditSpace.lean` is right about the generic route only: `main_room` takes a maximum over all heap base
addresses and gives no number. For a given program the heap semantics (`semAtF`) can be run symbolically with a stated
amount of memory, which is what `Space.lean` does. It is done by hand, program by program.
