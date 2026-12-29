# Reading a list that the program built: `rd o i`, `len o`, `len' o`

Design, 2026-12-29, base f1140e7e. **M** measured, **E** estimate. Nothing is built or proved yet.

**What is there.** A `List UInt8` that the program builds is already a block of words, the same as a `Buf`; `put` pushes the whole word, and only the low byte counts (`R.ls`: `ws.map toUInt8 = o`). The input is no value at all: two registers hold its place and length, `rd` and `len` have no list operand in the code.
The parser knows for every list which of the two it is: the types `inp` and `ls`. It refuses `rd o i` only because `o` is `ls`.

## Proposal: the parser chooses by the type of the list
| source | list is the input | list is built |
|---|---|---|
| `rd o i` | as today (`lbu`) | `bget o i &&& 255` |
| `len o` | as today | `bsize o` |
| `len' o` | as today | `bsize o`, as a `Nat` |

Both sides exist in the tree that the parser hands on. So `Spec/`, `Sem`, the ownership stage, the code generator and all three back ends stay as they are. The input costs what it costs today.

**Step 1.** `rd`, `len`, `len'` on every list of type `ls`: a `let`, a def's result, a field, a loop's state, a parameter behind the input.
**Step 2.** Parameters. Today the first `List UInt8` parameter of a def is the input, so `def last (o : List UInt8) := rd o (len o - 1)` can only be called with the input; with step 1 alone one writes `last x o`. Rule: the parameter is a built list if the def gives it to `put`, returns it, or passes it on to a parameter that is built; else the input. A stage before the parser marks the type.
A wrong guess can only refuse a program: read either way, the text means what Lean says. A def that only reads and is called with both is refused with a built list; `why` says so. Making two copies of such a def is a later step.

## Costs
| | per read | else |
|---|---|---|
| **choice by type** | input: 0. Built: a `bget` and about 4 instructions for the mask (E) | compiler + 1 KB (E) for step 1, + 1 to 2 KB (E) for step 2 |
| copy the input into a block at the start, one kind of list | sum over 1 MB: 65 M instructions instead of 48 M (M) | the copy: 54 M (M), so 119 M in all; 16 MB more memory for every program |
| a list that carries its origin, asked at each read | a branch at each read of the input too | two words for each list, all layers change |
| mask at `put` instead of at `rd` | 0 | one instruction for each `put`; `Sem`, the generator and its proofs change |

The kernels read the input and write with `put`: they stay byte for byte the same (E, to be checked).

## Ownership and freeing
`rd o i` on a built list *is* a `bget`: it borrows. So everything that holds for reading a `Buf` holds for it, without a new rule: read-only names, `rd` in the arguments of the `put` that takes the same list, readers called twice. Tried with `Buf` in the place of the list, all accepted by today's compiler (M): `bpush o (bget o 0)`, a loop that reads its own state, a field, `f o + f o`.
For MEMORY-SHARE's freeing the same: a list is not free before its last read, and a read is the same node as for a `Buf`.

## Proof
* `ParSpec` (the grammar, part of what `emitXs` means): the types of three words. About 15 lines. The words of the headline do not change; its meaning grows by the new programs.
* The parser's proof, both directions: the three prims. 300 to 500 lines (E).
* `ExprSpec`: the term must say `rd o i`, as Lean's does, where the tree says `bget .. &&& 255`. The tree has lost the word, so it comes from the side list, as `[]` and `bnew` do already. One lemma: `(l.getD i 0) &&& 255` is `rd` of the low bytes. 300 to 600 lines (E).
* The number rule: an index and a mask are `UInt64`; `len'` is a `Nat`.
* Step 2: a stage of its own with a specification, about 600 lines (E); the marked type in the parser.

## Tests
Random programs that build, read, append and carry lists in structures and loops, against Lean; most of them attacks: `put` of numbers above 255 and reading them back, reading behind the end, a list given away and read, a list that shadows the input's name, `rd` with input and built list in one expression. Planted mistakes: no mask; `len` of the input for a built list; `rd` that takes the list instead of borrowing it.
Programs: `diff` on short files, `sort` by a column, and gpl-os's `step` without its `phase` trick.
