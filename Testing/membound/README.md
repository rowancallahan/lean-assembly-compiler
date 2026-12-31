# `memoryNeeded` of four small programs

Run: `Testing/membound/check.sh`. The clause for the owner: `CLAUSE.md`.

Texts: `copyText`, `upperText` (ASCII upper case), `sumText` (byte sum, one byte out), `ex1`
(`Nano/Tests/MainWitness.lean`, `x2`). n = input length, any n up to `maxInput` = 2^20.

| theorem (`Space.lean`) | statement | round form |
|---|---|---|
| `copy_space` | `spaceC copyText input ≤ 2631 + 40 * n` | `copy_room`: `≤ 65536 + 64 * n` |
| `upper_space` | `spaceC upperText input ≤ 2631 + 40 * n` | `upper_room` |
| `sum_space` | `spaceC sumText input ≤ 2631` | `sum_room` |
| `ex1_space` | `spaceC ex1 input ≤ 2631` | `ex1_room` |

The exact ones follow the code generator's constants (2,000 bytes of each are its free margin); the round ones have room.

`spaceC` is 0 for a text without a program (`gOf = none`). `copy_gOf`, `upper_gOf`, `sum_gOf`, `ex1_gOf` name each
text's program.

| file | what it holds | axioms |
|---|---|---|
| `Sparse.lean`, `SparseParser.lean` (written by `gen_sparse.py`) | nano's parser over a sparse heap, each def proved equal to the parser's | standard three |
| `Parse.lean` | `C.y16 (C.s10 text) = serialize p` for the four texts: the parser's run, run by the kernel | standard three |
| `Mean.lean` | `srcRun` of each text is a plain Lean function | standard three |
| `Clause.lean` | the proposed Spec lines | |
| `Proposal.lean` | `compileC_serves` | standard three + Sail's |
| `End.lean` | from a RISC-V start state with 1 GiB of work memory each program ends with the right output | standard three + Sail's |
| `Planted.lean` | `copy_space` with slope 4 in place of 40 is false | standard three |

No hypothesis is left anywhere.

## Why the sparse parser

The parser's heap starts with 201,792 zero words, held as a list; the kernel cannot run it. The four texts need only 121
to 299 steps of the parser's machine. On a trie the kernel does them in seconds.

## The audit's "no upper bound is provable"

`Nano/Tests/AuditSpace.lean` is right about the generic route only: `main_room` takes a maximum over all heap base
addresses and gives no number. For a given program the heap semantics (`semAtF`) can be run symbolically with a stated
amount of memory, which is what `Space.lean` does. It is done by hand, program by program.
