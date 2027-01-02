# Reading a list that the program built: `rd o i`, `len o`, `len' o`

State 2026-12-29, base 301f4265. Compiler 702,856 bytes.

**What is there.** A `List UInt8` that the program builds is a block of words, the same as a `Buf`; `put` pushes the whole word, and only its low byte counts. The input is no value: two registers hold its place and length, and `rd` and `len` of it have no list operand in the code. Lean gives both one type, nano has to know which is which.

| source | list is the input | list is built |
|---|---|---|
| `rd o i` | `lbu`, as before | `bget o i &&& 255` |
| `len o`, `len' o` | as before | `bsize o`, as a `UInt64` or a `Nat` |

The parser chooses by the type it has for the list (`inp` or `ls`). `Spec/`, `Sem`, ownership, code generator and the back ends did not change; the kernels keep their code. In the tree a pair with one field, which no source text gives, says that a `bget` or `bsize` was a `rd`, `len` or `len'`, so the Lean term says what the source says.

## Which list is the input: `Bytes`
The first `List UInt8` of a def is the input, whatever its name, as before (`LIST_PARAM.md`). A list that the program built is written `Bytes`, a new word of the prelude:

    abbrev Bytes := List UInt8

    def last (o : Bytes) : UInt64 := rd o (len o - 1)

Lean sees no difference between the two; nano takes a `Bytes` parameter for a built list, always.
* Behind the input, `List UInt8` and `Bytes` are the same: `def f (x : List UInt8) (o : List UInt8)` stays.
* If a def's first list is `Bytes`, the def has no input, also if a `List UInt8` follows: that one is a built list too.
* In `m` the first list is the input, also written `Bytes`: `def m (x : Bytes) : Bytes`.
* Everywhere else (result, field, pair) `Bytes` is another way to write `List UInt8`. After `let o :` and in `(e : Bytes)` nano refuses it, as it refuses `List UInt8` there.
* A def that is called with the input and with a built list is refused. Write it twice.
* `Bytes` is a word like `Buf`: a def, type, field or variable of that name is refused.
* `why` says which def, and which of the two words to write.

**In the rules.** `Bytes` is the word 4 (`LexSpec.kwTable`). The last step of the desugaring, `BytSpec.byts`, writes `List UInt8` for it, and 21 for the word `def` of a def whose first list is `Bytes`. For a def with 21 the grammar (`ParSpec.pDef`) starts with "the input has been seen", so every list of it is a built one.
It does not reach the terms: they say `List UInt8`. The prelude that con-leche accepts (`PreludeOk`) has no `Bytes`, and does not need it.

Tried and dropped: a second reading of refused programs, chosen by the names of the parameters. The statement would have had to say how nano chooses.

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
Input: nothing. Built list: a `bget` and the mask. The compiler: 7,216 bytes (reading 3,196, `Bytes` 4,020).

## Ownership and freeing
`rd o i` on a built list is a `bget`: it borrows. A list is free after its last read, and a read is the same node as for a `Buf`.

## Tests
`Testing/nano/readbuilt/run.sh` (gate step `readbuilt`), nano's machine code against Lean's value:
* `cases.txt`: attacks, each with the verdict it must have: every way out above, words over 255, indexes near 2^64, names (shadowed, hidden, `_`, like a def), two lists in one def, loops that swap them; `Bytes` in every place where a type can stand, mixed with `List UInt8`, given the input, and as a name of the user's.
* `programs/`: `diff` and sort by a column, also against what they are for.
* `fuzz.py`: random programs. A third of the valid ones is refused: the generator mixes the kinds of lists on purpose.
* Seven planted mistakes.

gpl-os's `step` as a loop inside nano, without the C around it that calls it again: the same bytes on 101 keys, 2.0 times the instructions, 23 % more code (measured by hand with an earlier version of this feature; the program is GPL and not copied here).
