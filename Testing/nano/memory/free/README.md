# Freeing: prototype

Not part of the compiler and not proved. `stage.nano` is the ownership stage with frees, in nano's own language; `build.py` puts it and the free list into a copy
of the compiler's source.

    (cd Main && lake build Nano.Main.SemDefs); W=/tmp/free; F=Testing/nano/memory/free
    python3 $F/build.py $W                          # also: the new compiler compiles itself to the same bytes
    python3 $F/compare.py $W $F/programs/*.lean     # values as today, no block left
    python3 $F/planted.py $W                        # seven mistakes, each must be noticed

**Known:** `arm_in_value.lean` leaves a block: a list used up in one arm of an `if` that is itself a value. So `compare.py` ends with exit 1 on `programs/`.

**Two rules.** At the end of a path (definition, `if` arm, `let` body, a loop's next state) every live list is freed. A new list that a call only reads gets a
name in front of the call and is freed behind it.

**What will be proved:** not the stage, but its two checks. The eraser takes the frees out again and must find the original; the ownership check runs on the
result. If one says no, the program is compiled without frees.

| | today | with frees |
|---|--:|--:|
| compiler | 694,788 bytes | 709,956 bytes |
| self-compile | 2,270 M instructions, 260 MB | +5.8 %, 228 MB |

The allocator's proof: `Nano/Run/Alloc.lean`, `Nano/SelfHost/Bridge/AllocOk.lean`.
