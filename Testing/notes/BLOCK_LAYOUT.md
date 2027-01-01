# A block has a layout: the plan for obstacles a and b

For the owner. Nothing is built in the tree. **M** = measured or proved in a scratch file on 5afd23403, **E** = estimate.

**Short answer.** This is smaller than we thought. The proofs' heap may stay a heap of 8-byte cells; packed bytes are eight to a cell. What changes is the sentence "a block holds this list". The first step touches **14 files of 51** that speak of the heap, changes no byte of the compiler and nothing in `Spec/`.
**My advice:** step 1 before arrays, the rest when a program needs it.

## 1. What is in the way today

One sentence in the proofs, `BufAt`, says two things at once: where the block lies, and that cell number i is number i of the list. And "the lists in use" (`AH`) maps an address to a whole list of 8-byte numbers. So there is no place to say "bytes, packed" (a) or "only a part of it" (b).

## 2. The interface

    /-- a layout: which 8-byte cells stand for a list -/
    structure Lay (α : Type) where
      cells : List α → List UInt64

    BlkAt L hb r H a l :  at address a lies a block with room for r cells; its head says the length of l and r; then come L.cells l

| layout | `cells` | for |
|---|---|---|
| `lay64` | the list itself | today's `Buf` and `List UInt8` |
| `lay8` | eight bytes in a cell, the first lowest | packed bytes; 16 and 32 bits the same way |
| `layW f` | the words `f x` of each element, side by side | arrays of structures |

* **Two levels, each with its own proofs.** The allocator and "blocks do not overlap" see only cells and never ask what they mean. The layout alone says which value the cells stand for. So a new layout needs no new proof about memory management.
* **Proved (M):** with `lay64` the new sentence is today's, by definition (`rfl`). With `lay8`, reading byte i of a packed list is reading cell i / 8 and taking its byte i % 8 (40 lines, standard axioms only). Writing a byte is not proved yet.
* **A heap of bytes is not needed.** The machine model stores 8-byte cells too and has byte loads and stores on them (`lbm`, `sbm`). The rule for all three processors allows them in the work memory already (`bok`, `sok` in Nano/Run/JLay.lean), so the processors' proofs need nothing new.
* **A part of a block (b):** the block stays whole in the list of blocks in use. Beside it comes a second sentence, "from address p on lie the n cells that are number k to k + n of this block". It is good for reading while the block is lent. A part that may be **written** needs more: the contracts of all defs say "a list that was not given is as before". That is another obstacle and stays out of this plan.

## 3. What it touches

Counted (M), by what the files say of the heap:

| files | what they see | step 1 |
|--:|---|---|
| 14 (11,900 lines, about 310 of them on blocks; 3 are the examples by hand) | which list a block holds: `HeapRel`, `AllocOk`, `PushOk`, `MainBridge`, `-Node`, `-Prog`, `MainConv`, `-X`, `-F`, `ByHand`, `ByHandRules`, `App`, `Swap`, `Wrong` | change |
| 18 | cells and addresses only: the allocator's code, growing, the reads and writes | stay |
| 19 | hand the heap on | stay |

`Spec/`, the main theorems, the three processors' files and `Nano/Codegen`: untouched by step 1.

## 4. Steps, each builds and can go green alone

| | step | compiler's bytes | proof lines (E) | days (E) |
|--:|---|---|--:|--:|
| 1 | `Lay` and `BlkAt`; blocks in use hold cells and a length; every list still has `lay64` | the same | 400 | 1 to 2 |
| 2 | reading a part: the second sentence, and "lent part" as an argument of a routine by hand | the same | 400 | 1 to 2 |
| 3 | packed bytes for routines by hand: rules for reading and writing one | the same | 300 | 1 |
| 4 | packed bytes in the language: `List UInt8` and `ByteArray` with `lay8`, read, write, push, growing | new, about +2 KB | 2,500 | 5 or more |

* Step 1 is right only if the compiler does not change: same `B2.bin`, same statements, `memoryNeeded` the same. That is its test.
* Step 4 is the only expensive one. It gives 8 times less memory for byte lists; whether a program gets faster is not measured. It also changes what "a full list" means (room counts cells, length counts bytes) and how the output is copied.
* **Each step that touches the code:** values against Lean on three targets; lengths 7, 8, 9 and around each growth; two thirds attacks. First planted mistakes: byte i % 8 from the wrong end, a byte store that wipes its seven neighbours, the room taken for a number of bytes.

## 5. Before or after arrays?

* **Step 1 before.** The first version of arrays is today's `Buf` under another name, so it does not need layouts. But it adds new sentences about blocks, in the same 14 files, and each would have to be changed afterwards. Done first it costs one or two days.
* **Arrays of structures (ARRAYS.md, section 11) gain most:** "elements side by side, w words each" is then one layout with one proof, not a rule in the types stage for each type.
* **Steps 2 to 4 after arrays**, and step 4 only with a program that needs it.

## What could go wrong

`MainBridgeNode` has a third of the uses, and its proofs open the sentence about a block in many places. If they need more than names, step 1 takes longer: **I stop and report after two days.** The Nat branch (nat4) changes six of the 14 files too (`MainBridgeNode`, `MainConv`, `-X`, `-F`, `ByHand`, `ByHandRules`), so step 1 goes on top of it, not beside it.

## Your decision

Step 1 before arrays: yes or no?
