# Freeing: how it works and its tests

The ownership stage (`Nano/Ownership/Drop.lean`) writes `let s := free j` where a list that the def owns is dead. The proof is about what is checked, not about what is
written: a def with frees must be the def of the input when its new names and frees are taken out (the eraser `w24`), keep the ownership rules (`o35`) and the scopes
(`w33`). If a check says no, the program is compiled without frees. So the value is that of the text, which knows no `free`:
`code_with_frees_has_value_without` (`Nano/Main/Frees.lean`), with an example that frees (`Nano/Tests/FreeWitness.lean`, `Nano/Tests/AuditWitness.lean`).

**Three rules of the stage.** At the end of a path (definition, `if` arm, `let` body, a loop's next state) every live list is freed. A new list that a call only reads
gets a name in front of the call and is freed behind it, and so does an argument that reads a list which a later one uses up. A list that only one arm of an
`if` uses up, where the `if` is itself a value (`let c := if a < 3 then bpush b 1 else mk 2`), is freed in the other arm (`w51`).

A value of a new name that is itself a pair of one, `len o` of a built list, gets a pair of one around it (`w52`): the eraser takes one away there, and only there.

**Refused since then:** a def that nobody calls and that would be refused if it were called with lists, such as `bpush (f b b) 1` with `f b c := c`.

## Tests (gate step `own`)

    W=/tmp/free; F=Testing/nano/memory/free
    python3 $F/build.py $W                          # the compiler as native programs; the check accepts the compiler's own source
    python3 $F/losses.py $W $W/losses               # 975 programs that must stay accepted
    python3 $F/compare.py $W $F/programs/*.lean     # values as without frees, the check never says no, no block left
    python3 $F/planted.py $W                        # thirteen mistakes in the stage, each must be noticed
    python3 $F/eraser.py $W                         # the eraser and the scopes on right and wrong trees, and without each of their conditions
    python3 $F/limits.py $W                         # how much the compiler takes in 256 MB
    python3 $F/free_rule.py $W                      # 22 kinds of a wrong `free` are refused, their right twins accepted; four mistakes in the rules

| compiling the same source (that of b23de890) | b23de890 | with frees |
|---|--:|--:|
| instructions | 2,433 M | 2,467 M |
| size of the result | 726,840 | 675,472 |

Lists grow: `Testing/nano/memory/grow/` (`test.py WORKDIR`, `planted.py WORKDIR`), `Testing/notes/GROWING_LISTS.md`.

The allocator's proof: `Nano/Run/Alloc.lean`, `Nano/SelfHost/Bridge/AllocOk.lean`; its machine code: `Nano/Run/AllocRun.lean`, `Nano/Run/AllocEV.lean`.

## Cost, and one saving that was measured and dropped
Freeing makes the compiler 9.7 % slower (instructions, the text of 22e13773): the looks that place the frees 5.5 %, the second check of the changed defs 3.6 %, the rest 0.6 %.
The kind inference repeats its last round only to see that nothing changes. Leaving this round out where that is sure (no changed kind had been read before in a way that matters) gives the same kinds on the
compiler and 7,500 programs, but saves only 2.3 %, for 3,756 bytes more and changes in the part of `Own` that the proof goes through. Not done.
