# Memory managed by hand: what must stay possible
The owner, 2027-01-01: manually, or partly manually, managed memory is a **big wish, so that nano can compete with C on speed**. The owner decides its specification later. Until then every new feature and every change of `Spec` leaves the way open. Nothing here is decided but that.

**Later the same day:** handing over a proof that it is safe is the good way. Not built now. Speed against C does not matter now and is optimised later; what matters now is **room in the specification**.

## What exists
`ByHand` (`MEMORY_INTERFACE.md`): a function of the program gets machine code written by hand, together with proofs that it does what the function says and harms no other list. An entry without proofs cannot be written down. `with_correct` and `with_runs` give the compiler's theorems with such entries.
**What it lacks for the wish:** the code is written instruction by instruction; the compiled nano does not know these entries (`codeWith` is a Lean function); only numbers and lists of numbers; one prover's proof per routine, by hand.

## What `Spec` leaves open today, and has to go on leaving open
1. **No method of memory management.** `Spec/Alloc.lean` says only that blocks in use do not overlap and how much is in use at most. Cells may have any size, also 1 byte. So arenas, pools, stacks and blocks of any size fit in.
2. **Memory changes only inside the work and the output block.** What happens inside the work block is not said. Keep it so.
3. **The program's meaning is a Lean function** and says nothing about places in memory. Management by hand is a second layer below it, with a proof that it gives the same value.

## What is closed today: questions for the owner's specification
| today | why C is faster there | question |
|---|---|---|
| a number in a list takes 8 bytes, a byte too | 8 times the memory to move for bytes | packed bytes, 16 and 32 bits; same question as `MUST_FIX_TYPE_ENCODING.md` |
| input, output and work block never overlap | C may change the caller's buffer in place | a second form of call, in which input and output are the same block? |
| input at most 1 MiB, all there at the start | C reads in pieces or maps a file | a larger limit; pieces |
| one work block, given at the start | C asks for more when it needs it | later requests to the system (LeanBox too) |
| how the proof reaches the compiler | | direction chosen: a proof handed over, as in `a[i]'h`. Open: who checks it, Lean, or nano for a small certificate |
| what the user writes | | a few operations (take, give back, read, write, lend a part) used in a Lean function; compared with the plain function by a proof |
| one thread | C has several | not now |

## Two things the owner will add to the specification later (said 2027-01-01)
1. **Input and output may share memory.**
2. **Asking for more memory while the program runs, with two sources behind it:** Linux's `malloc`, and the one of our own system.

How the second can fit (a proposal, not decided): `Spec` has **one contract** for a request, and each source is an instance of it. The contract says: the answer is a block of at least the size asked for, aligned, apart from every block in use, and nobody else changes it until it is given back; or "no memory", and then the program ends with -12 (ENOMEM). The program's result never depends on the address.
* **Linux:** the contract is an assumption about the C library or the kernel, named in the theorem. Smaller to trust: ask the kernel itself (`mmap`) and divide the block with nano's own proved allocator.
* **Our system:** the contract is to be a theorem about the kernel, so nothing is assumed.
* For both, the machine models need a word for "the program calls the system here and goes on afterwards". Today a run is one piece without calls outside.

## Rules for everybody until then
* A new type or feature (large `Nat`, arrays, closures, lists of structures, trees) states its **meaning** without addresses, and its **layout in memory** in one place, as a definition that can be replaced. No other file may count on offsets or on 8 bytes per element.
* The three ways to hand over a list stay apart and stay visible in the interface: a word, given for good, lent for reading. A fourth, "lent for writing", must be addable without changing those.
* No optimisation that is right only if nano's own allocator took the block.
* If reference counts ever come: programs that need none pay nothing for them.
* What closes one of these doors is asked first.

## Where today's proofs are not open yet (found by MEMORY-SHARE, 2027-01-01; hardest first)
Nothing in `Spec/` is in the way. The rule about 8 bytes per element above is a wish, **not true today**:
* **The heap of the proofs holds 64-bit words** (`Hp.m`, Nano/Run/HeapEV.lean; 30 files use it). Packed bytes need a heap of bytes, or words with parts. The largest piece.
* **A block is one whole list** (`AH`, HeapRel.lean). Nothing can point into the middle, so "lend a part" cannot be said.
* **Contracts:** every def's contract says that a list not given for good is as before. "Lent for writing" changes that sentence and each proof that uses it.
* **One heap grows up, one stack grows down**, and "no room" means that they meet. A second area, or a second source of memory, breaks this; `memoryNeeded` is the peak of nano's own allocator for the same reason.
* **A run is a function of the start state.** What `malloc` answers is not: a request to the system needs a run with an unknown answer.
* **The input is a thing of its own**, only read. Sharing memory between input and output needs a rule that nobody reads the input after the first write.

Open questions: does the limit of 2^28 elements (status -105) stay with memory by hand? Who may give back which hand-made block (freed blocks are kept by size, with 16 bytes in front)?
If something is prepared early, then the first two together: a block has a layout, and the layout gives its bytes and its value.

## Speed
Memory is one part. The other: keeping values in registers, fewer checks of bounds, 16 bytes at a time, better division. The last comparison with `gcc -O2` (2026-12-04, RISC-V, instructions counted, the **first** compiler, small loops only; `archive/BENCH_FRONTX.md`): 2.7 to 6.7 times as many without the optimiser, about 1.0 to 1.5 times with it in most loops. **For nano itself there is no such table yet.** Not needed now (owner). When speed gets its turn: about ten programs (sum, copy, sort, search, hash, a table, a tree), nano against `gcc -O2`, time and memory, and for each the part that memory causes.
