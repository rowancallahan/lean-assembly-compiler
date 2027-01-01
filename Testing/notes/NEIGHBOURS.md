# Who else does this (looked at 2027-01-01, from their READMEs and TRUST files; nothing of theirs was built here)
| | LeanLean | CertiLean | TitaniumLEAN | nano + LeanBox |
|---|---|---|---|---|
| where | colsephiroth/leanlean, Apache-2.0 | Robertboy18/CertiLean | miolini/tlean | here |
| what | Lean functions to machine code, each with its own proof | checks the C that Lean's own compiler makes, one function at a time; some down to x86-64 by CompCert4Lean | a new Lean (checker, parser, code by LLVM) made from checked specifications | one compiler, proved once for all programs, compiles itself; and a system that confines any machine code |
| proof | made anew for each program; can fail or take too long (59 of 181 programs) | the same | of the specifications; the code by MLIR and LLVM is not proved | none to make for a new program but that the text is read as Lean reads it |
| language | wide: `Nat` of any size, arrays, strings, functions as values, own types, `for`; 34 of 181 ordinary programs whole | what Lean's compiler takes | aims at all of Lean | narrow: numbers to 64 bits, byte lists, structures, enums, `Option` |
| machines | x86-64, ARM (own description, 131,088 and 11,200 instructions compared with chips), some WebAssembly | x86-64 for some | LLVM's | RISC-V on Sail, ARM on DeepMind's, x86-64 on Kraken |
| without Linux | planned | no | no | yes, in QEMU |
| a system that confines programs, with proofs | no (an operating system is their far goal) | no | no | **LeanBox** |

**What follows, for "stay in your lane":**
1. Ours alone: LeanBox, and a compiler that is itself proved and compiles itself. A wide Lean compiler with proofs: LeanLean is ahead, and growing.
2. Before arrays, closures and large numbers are built into nano for lean-svg and lean-align, try how much of both LeanLean compiles. Its programs can run in LeanBox as any other machine code.
3. To borrow with credit (Apache-2.0: nano's side, not the GPL branches): their corpus of 181 programs as a test set; their way of planting wrong chip descriptions (1,111 for x86-64); the rules for counting references.
