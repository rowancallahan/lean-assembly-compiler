# Can a program of nano give up? (a note; nothing here is proved for our six yet)
`Full` (One.lean) lets the machine stop with "too little memory" when `semOf` is `none`. For an input of at most 1 MiB there are two reasons: the program needs more than 384 MiB of work memory, or one of its lists gets over 2 MiB (2^21 bytes).

**In the run of Whole1.lean** all six run: `sys` in every round, `boxtables` four times and `boxgates` once at the start, `show` whenever the screen is drawn, `words` and `fat` after Enter. That none gives up is a hypothesis there.

**The work memory** is within reach. `code/Space.lean` has a proved measure: `work_memory` says, for every input, that the program needs at most the `bound` that `cost` reads off its text. It was made for the 23 programs of the other tree and asks nothing of a program but that it is read (`pOf`). Computed for our six, by running `bound` and not by a proof:

| program | bytes, whatever the input is |
|---|---|
| words | 16777399 |
| boxgates | 16777495 |
| boxtables | 16777495 |
| show | 16777815 |
| sys | 16777975 |
| fat | 33554711 |

The base gives 402653184. So this reason can go away for all six, in `Full` itself and not only in one run. What it costs: for each a proof inside Lean of which program its text denotes (`Space.denotes`). The proofs on the tree (texts/made/TREE.md) come by that for words, boxgates, boxtables, show and fat. For `sys` it is the large part, and not done.

**The lists.** `Grow.fits` (code/Grow.lean) proves it from a table that one writes by hand, one line for each function: how long its result is at most, in the lengths of its arguments (`code/*_room.txt`, 23 examples). For words, boxgates and boxtables the table is short: the output is at most twice the line, 4256 and 16384 bytes. `fat` has a table already (`code/fat_room.txt`). `show` and `sys` need one each; not looked at how hard that is.

**To run the compiled code inside Lean** is not needed for either, and would say something about one input only.
