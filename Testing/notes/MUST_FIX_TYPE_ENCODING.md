# MUST FIX: structures and enums have no agreed encoding yet

**Status: OPEN. Temporary by the owner's decision (2026-12-28). The owner has to sit down and settle this.**
Do not close, archive or shorten this note until the owner has decided the encoding and the theorems state it.
**Whoever reports to the owner: remind them of this note when structures reach green, and again when their review starts.**

**2026-12-30: still open.** The owner has accepted a START for the bytes of numbers, structures, enums, trees and lists (`TREES.md`, "Decided" and section 5; proofs in `Testing/nano/trees/Bytes.lean`) and will go through it again. Nothing in nano writes such bytes by itself.

## What is open
How a value of a user's type looks from outside nano: in memory, and in a program's output. The owner: "their encoding
matters for output".

## Where it stands
- A nano program reads bytes and writes bytes (`m : List UInt8 → List UInt8`). A structure or an enum can't be the input
  or the output of a program, so today no output depends on an encoding that nano chose. The program writes its own bytes.
- Inside, nano treats a structure as nested pairs of its fields and an enum as the number of its constructor. The theorem
  speaks about that version of the program. That the swap keeps the meaning is tested, not proved in general.

## What is allowed until then (owner, 2026-12-28)
1. Structures as pairs of their fields, enums as numbers, inside the compiler and in the theorem.
2. Next to that, a **type record** for every declared type: its name, structure or enum, its fields with their types or
   its constructors, the type that stands for it, and its encoding: `undefined`.
3. `undefined` is a value of its own in Lean, not a byte. Nothing writes it. If nano ever needs an encoding that isn't
   settled (a structure as output, in shared memory, across a call from outside), it must **refuse the program**.
   A placeholder byte in the output would look like data, so there is none; the owner may still choose one.

## To decide
1. The layout of a structure: order, size and alignment of fields; the same as Lean's own objects, as C's, or neither.
2. The numbers of an enum's constructors, and what a number that is no constructor means when it comes from outside.
3. Whether a structure or enum may be a program's input or output, and through which function to bytes.
4. Whether the headline speaks about the user's types, with an encoding function, instead of pairs and numbers.
5. How this fits the memory design (MEMORY_DESIGN.md) and recursive types.
