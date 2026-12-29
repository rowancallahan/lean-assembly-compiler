# Reading a list that the program built: `rd o i`, `len o`, `len' o`

State 2026-12-29, base 301f4265. Compiler 698,836 bytes.

**What is there.** A `List UInt8` that the program builds is a block of words, the same as a `Buf`; `put` pushes the whole word, and only its low byte counts. The input is no value: two registers hold its place and length, and `rd` and `len` of it have no list operand in the code. Lean gives both one type, nano has to know which is which.

| source | list is the input | list is built |
|---|---|---|
| `rd o i` | `lbu`, as before | `bget o i &&& 255` |
| `len o`, `len' o` | as before | `bsize o`, as a `UInt64` or a `Nat` |

The parser chooses by the type it has for the list (`inp` or `ls`). `Spec/`, `Sem`, ownership, code generator and the back ends did not change; the kernels keep their code. In the tree a pair with one field, which no source text gives, says that a `bget` or `bsize` was a `rd`, `len` or `len'`, so the Lean term says what the source says.

## Which list is the input
The first `List UInt8` of a def, whatever its name, as before (`LIST_PARAM.md`). A list that the program built comes behind it: `def last (x : List UInt8) (o : List UInt8) := rd o (len o - 1)`, called `last x o`. A def without the input as its first list is the next step.

## Every way out of a built list
A word above 255 in the block must never show. All ways by which something of a list leaves it:

| way | |
|---|---|
| `rd o i` | masked, wherever it stands: comparison, shift, index, argument, field, result |
| `len o`, `len' o` | the number of words, no word itself |
| the result of `m` | the end of the program writes low bytes |
| `put o v`, a call, a field, a pair, a loop's state, `if` | the list goes on as a list |
| `o == p`, `==` of structures with a list, `match o with`, `o.length`, `o ++ p`, `bget o i`, `bsize o`, `bset o i v`, a list for a `Buf` | refused |

**Whoever adds a way (equality, `match`, `++`, an operation written by hand in machine code) must take the low byte of every word.** `cases.txt` has a program for each line; a new way gets one with words above 255.

## Costs
Input: nothing. Built list: a `bget` and the mask. The compiler: 3,196 bytes.

## Ownership and freeing
`rd o i` on a built list is a `bget`: it borrows. A list is free after its last read, and a read is the same node as for a `Buf`.

## Tests
`Testing/nano/readbuilt/run.sh` (gate step `readbuilt`), nano's machine code against Lean's value:
* `cases.txt`: attacks, each with the verdict it must have: every way out above, words over 255, indexes near 2^64, names (shadowed, hidden, `_`, like a def), two lists in one def, loops that swap them.
* `programs/`: `diff` and sort by a column, also against what they are for.
* `fuzz.py`: random programs. Many valid ones are refused: the generator often takes a built list as a def's first list.
* Four planted mistakes.
