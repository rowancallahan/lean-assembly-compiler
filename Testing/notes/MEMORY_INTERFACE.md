# Memory by hand: what depends on what

A routine written by hand is a Lean structure, `ByHand`, that **contains its proofs**. A table of routines is a list of such structures, so a table with an unproved routine cannot be written down.
`codeWith enc B text` compiles a text with the table `B`, or says why not. For now it is a Lean function. The compiled compiler does not know tables.

## swap01 from beginning to end

The whole file is `Nano/Tests/ByHand/Swap.lean`, 200 lines, most of them for the machine code.

**1. The def in the program.** It stays an ordinary Lean function, and nano can compile it without the routine too.

    def swap01 (b : Buf) : Buf := if bsize b < 2 then b else (let x := bget b 0; let y := bget b 1; bset (bset b 0 y) 1 x)

**2. The entry.** `show.lean` prints `d`, `sig`, `take` and `give` for a program.

    def swap01 : ByHand where
      name := "swap01"
      d := ..                     -- the def as the parser gives it
      sig := ([.b], [.b])         -- the types: a list to a list
      take := [1]                 -- 1: the list is given to the routine; 2 would be: only lent
      give := [1]                 -- the result is a list: a new one or one that was given
      code := ..                  -- ten instructions
      run := ..                   -- what they do to memory
      placed := ..                -- proof 1
      does := ..                  -- proof 2
      place := ..                 -- proof 3

**3. The proofs.**

| field | says | rules to prove it with |
|---|---|---|
| `placed` | the instructions do what `run` says, in nano's calling convention; they use only registers that are free, and leave the stack above and all other memory alone | `Nano/Run/HandRules.lean`: one rule per instruction, `SStarX.take` and `.give` to call the allocator |
| `keep` (in `run`) | the lists take no new memory, or 2,000 bytes stay free above them: the pushes of the caller ask for no room (PLAN_ROOM.md) | `Nano/Run/Open.lean`: `keep_take`, `keep_push`, `keep_give`; `Still` for a routine that takes none |
| `does` | `run` gives the value of the def, and every list that was not given to the routine is as before | `Nano/Main/ByHandRules.lean`: `read_at`, `write_at`, `noStack_does`, `withBlock_does` |
| `place` | `run` does the same wherever the heap lies | `noStack_place`, `withBlock_place` |

`does` is where a memory mistake shows. The prover may use that a given list is no other argument. Two lent lists may be the same one.

**4. The use.** `codeWith id [swap01] text` is the code. A small program with one call takes 283 instructions instead of 364.

**5. The four ways it is refused.**

| | what happens |
|---|---|
| not used: no def of the program is this one, or it was changed (`bsize b < 3`) | `refused: swap01: no def of the program is this one` |
| the modes differ: the routine wants lists for itself that the compiler only lends | `refused: app: the compiler has the arguments as [0, 1, 2, 2, 0] (0 a word, 1 given, 2 lent), the routine as [0, 1, 1, 1, 0]` |
| a def with `+` or `*` on `Nat`: the def itself has one, or a def that stands in front of it in the file | `refused: swap01: it has `+` or `*` on `Nat`s, or a def in front of it has: the frees change which of two stops comes first` |
| no proof | Lean does not accept the entry: `Fields missing: does`. There is no switch to skip it. `sorry` would show in `#print axioms` |

The third way is a limit to know of. A sum or product of `Nat`s stops the program at 2^64 (status −75), and a full list stops it, too (−105). The compiler frees lists early, so the two stops can
come in the other order than in the text; the proof for a program with routines covers that only where the routine has no such operation in it or in front of it. **The way out: put the defs with
the routines at the top of the file**, in front of every def with `+` or `*` on `Nat`. `-`, `/` and `%` on `Nat`, and all operations on `UInt64`, are no problem.

## The other examples

| file in `Nano/Tests/ByHand/` | shows |
|---|---|
| `Own.lean`, `dot2` | direct memory management: takes a block, writes two products, reads them, gives it back |
| `App.lean`, `app` | a loop over two lent lists, which may be the same (`app n bnew a a 0`); a list that gets full moves to a block twice as large, by the routine every push uses (`growT`, `SStarX.grow`) |
| `Applies.lean`, `AppliesRv.lean` | one program with `swap01` that frees: it meets every assumption of `with_correct`; the theorem's result for it on the RISC-V model. **Assumed: the parser's run on this text, checked by running** (Lean's kernel cannot do that run) |
| `Wrong.lean` | three routines with a mistake, each with the theorem that `does` is **false** for it: a write past the end, a use after the block was given back, two names for one block |

## Files

    Nano/Run/Alloc            what taking and giving back a block does (takeS, giveS)
    Nano/Run/AllocCode, AllocRun, AllocEV      the machine code does that
    Nano/SelfHost/Bridge/Layout                what a block holds (Blk), and which cells stand for a list (CellLay)
    Nano/SelfHost/Bridge/AllocOk               INTERFACE 1, the allocator; PushOk: a push
    Nano/Run/Grow, GrowRun, PushEV             a full list moves; the machine code does that
    Nano/Run/HandCode         the program with routines, `Placed`; Nano/Run/HandRules  the rules for `placed`
    Nano/Main/ByHand          INTERFACE 2, the table
    Nano/Main/ByHandRules     the rules for `does` and `place`

**What a block holds** (`Layout.lean`). Two levels. A block `Blk` is a number of elements and some 8-byte cells; the allocator and "blocks lie apart" know only that. A layout `CellLay` says which cells stand for a list. Every list has the layout `lay64` today, one number in a cell:
`BufAt`, "the list l lies at a", is `BlkAt` for the block `lay64.blk l`, by definition (`bufAt_eq`). Another layout (packed bytes, arrays of structures) needs its own rules for reading and writing, and nothing new about the allocator.

**Interface 1, the allocator** (`AllocOk.lean`). `AHeap hb κ H σ` says that the heap `H` holds the blocks `σ` (address to block) and that every free block is on the list of free blocks.

* `AHeap.take`: the block was nobody's, now it has no element, all others are as before.
* `AHeap.write`: a block is written, all others are as before; `AHeap.writeL`: the same where a list becomes another one.
* `AHeap.give`: a list is given back; nobody has it any more, all others are as before.
* `AHeap.push` (`PushOk.lean`): a push; a full list moves, its new block was nobody's, the old one is free.
* `AHeap.room`: with 2,000 + 8 (r + 2) bytes between heap and stack there is a block for r numbers; 2,000 bytes stay free above every new block (PLAN_ROOM.md). `AHeap.take_fail`: a refusal means no room, never a broken heap.

**Interface 2, the table** (`ByHand.lean`). The compiler proof uses one theorem, `hand_facts`: if `codeWith` gives code, every routine in it fits its def. From this come `with_correct` and `with_runs`.
They are Spec's `CompileCorrect` and `CompileRuns`, for every target with a proved translator:

| target | the compiler | theorems | tests run it |
|---|---|---|---|
| x86-64 | `compileWith C.e125 B`, the translator of the headline's x86-64 compiler | `with_correct_x86K`, `with_runs_x86K` on Kraken's model (`Testing/x86/X86K/XByHand.lean`) | natively |
| ARM | `compileWith rv2arm B` | `with_correct`, `with_runs`; no instance for one machine model is written down yet | in qemu |
| RISC-V | `compileWith id B` | the same; `AppliesRv.lean` uses them on the RISC-V model | in `nanorun` |

## What is guaranteed, and what is not

* **The empty table is today's compiler**: `with_none : compileWith enc [] = compileOn enc`. Same bytes, same theorems. For x86-64 `none_x86`: every text that the headline's compiler accepts gives the same bytes.
  The headline does not mention tables and has not changed.
* **How much memory a program with routines needs** is its own number, `spaceWith`: the least size from which on the run with the routines does not run out. It cannot be Spec's number for the same text,
  because a routine may use more or less memory than the def that it replaces. `memoryNeeded` in Spec is unchanged; `spaceWith` is what `compileWith` reports to it.
* **Only defs that call no other def** can have a routine. The proof `does` must hold whatever the other defs mean, and a routine has no way to call them.
* **One routine, all targets.** A routine is written in nano's own small instruction set, in RISC-V names, and proved once; the translators make x86-64 and ARM code of it. No new proof for each target.
  Not every instruction can be translated. If one cannot, that target refuses the whole table with `the target's encoder refuses the code`; there is never wrong code.

  | | x86-64 | ARM | RISC-V |
  |---|---|---|---|
  | registers x1, x5, x6, x7, x10, x11, x14, x15 | yes (r15, rax, rcx, rbp, rdi, rsi, r9, r10) | yes | yes |
  | x16, x17 | no | no | yes |
  | x0 as the first register of a branch | no: write `beq a 0`, not `bgeu 0 a` | yes | yes |
  | shift by a register | only by x6 | yes | yes |

  `Testing/x86/X86K/XByHandEx.lean` checks the three examples for x86-64.
* **One run is not proved but checked**: the kinds of the arguments are found by the same untrusted search as in the compiler, and then checked by the proved rules (`OwnSpec.progOk`).
  If they were not found, `codeWith` refuses. It has not happened in the tests.
* A routine may *read* memory that is not its own. No value can depend on it.

## What the owner may want to move to Spec later

Nothing here names a file of Spec, except `ByHand.lean` in the statements of `with_correct` and `with_runs`. The imports from Spec are where they were (`TopOn`, `HostOk`).

* If the headline should speak about tables: `ByHand`, `Does`, `Left`, `Placed`, and what they need (`AHeap`, `takeS`, `giveS`, the calling convention `Called`, `Returned`, `Stopped`).
* If only the promise about memory should: `Does` and `Left` (60 lines) with `AHeap`.
* `spaceWith`, if Spec should say how much memory such a program needs.

## Tests

`python3 Testing/nano/memory/byhand/test.py DIR` (gate step `byhand`): the empty table gives the bytes of B2.bin and of nano's x86-64 compiler, values with and without routines on x86-64, ARM and RISC-V against a second calculation in Python, a full list,
100,000 blocks taken and given back, and every refusal with its text.
