# Freeing: how it works and its tests

The ownership stage (`Nano/Ownership/Drop.lean`) writes `let s := free j` where a list that the def owns is dead. The proof is about what is checked, not about what is
written: a def with frees must be the def of the input when its new names and frees are taken out (the eraser `w24`), keep the ownership rules (`o35`) and the scopes
(`w33`). If a check says no, the program is compiled without frees. So the value is that of the text, which knows no `free`:
`code_with_frees_has_value_without` (`Nano/Main/Frees.lean`), with an example that frees (`Nano/Tests/FreeWitness.lean`, `Nano/Tests/AuditWitness.lean`).

**Two rules of the stage.** At the end of a path (definition, `if` arm, `let` body, a loop's next state) every live list is freed. A new list that a call only reads
gets a name in front of the call and is freed behind it, and so does an argument that reads a list which a later one uses up.

**Known:** a list used up in one arm of an `if` that is itself a value stays when the other arm runs (`programs/arm_in_value.lean`). Its memory comes back at the end of
the run only.

**Refused since then:** a def that nobody calls and that would be refused if it were called with lists, such as `bpush (f b b) 1` with `f b c := c`.

## Tests (gate step `own`)

    W=/tmp/free; F=Testing/nano/memory/free
    python3 $F/build.py $W                          # the compiler as native programs; the check accepts the compiler's own source
    python3 $F/losses.py $W $W/losses               # 975 programs that must stay accepted
    python3 $F/compare.py $W $F/programs/*.lean     # values as without frees, the check never says no, no block left
    python3 $F/planted.py $W                        # eight mistakes in the stage, each must be noticed
    python3 $F/eraser.py $W                         # the eraser and the scopes on right and wrong trees, and without each of their conditions
    python3 $F/limits.py $W                         # how much the compiler takes in 256 MB
    python3 $F/free_rule.py $W                      # 22 kinds of a wrong `free` are refused, their right twins accepted; four mistakes in the rules

| compiling the same source (that of b23de890) | b23de890 | with frees |
|---|--:|--:|
| instructions | 2,433 M | 2,467 M |
| size of the result | 726,840 | 675,472 |

The allocator's proof: `Nano/Run/Alloc.lean`, `Nano/SelfHost/Bridge/AllocOk.lean`; its machine code: `Nano/Run/AllocRun.lean`, `Nano/Run/AllocEV.lean`.
