# Freeing: prototype

Not part of the compiler and not proved. `stage.nano` is the ownership stage with frees, in nano's own language; `build.py` puts it and the free list into a copy
of the compiler's source.

    (cd Main && lake build Nano.Main.SemDefs); W=/tmp/free; F=Testing/nano/memory/free
    python3 $F/build.py $W                          # also: the new compiler compiles itself to the same bytes
    python3 $F/compare.py $W $F/programs/*.lean     # values as today, no block left
    python3 $F/planted.py $W                        # seven mistakes, each must be noticed
    python3 $F/eraser.py $W                         # the eraser on right and wrong trees, and without each of its conditions

**The rule for `free`** (`OwnSpec.finP`, in the compiler): a list that the def owns, live, dead behind it. `free_rule.py` (gate step `own`): 16 kinds of a wrong
`free` are refused, 16 right twins accepted.

**Known:** `arm_in_value.lean` leaves a block: a list used up in one arm of an `if` that is itself a value. So `compare.py` ends with exit 1 on `programs/`.

**Two rules.** At the end of a path (definition, `if` arm, `let` body, a loop's next state) every live list is freed. A new list that a call only reads gets a
name in front of the call and is freed behind it.

**What will be proved:** not the stage, but its two checks. The eraser takes the frees and names out again and must find
the original, each new slot is named once, and a name
is used at one place, in whole and not behind an `if`, a `let` of the program or only in a `free` (theorem: `Nano/SelfHost/Bridge/EraseSem.lean`); the ownership check runs on the
result. If one says no, the program is compiled without frees.

| | today | with frees |
|---|--:|--:|
| compiler | 696,140 bytes | 717,604 bytes |
| self-compile | 2,277 M instructions | +5.8 % |
| its memory (measured on an earlier base) | 260 MB | 228 MB |

The allocator's proof: `Nano/Run/Alloc.lean`, `Nano/SelfHost/Bridge/AllocOk.lean`; its machine code: `Nano/Run/AllocRun.lean`, `Nano/Run/AllocEV.lean`.
