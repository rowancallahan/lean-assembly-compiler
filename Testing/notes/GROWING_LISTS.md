# Lists that grow: the plan

For the owner. Written before anything was built; **what is built, and what it measured, stands at the end.** **M** = measured, **E** = my estimate, **P** = read off a proof or a definition that exists.

A list starts with room for 4 numbers. When it is full, nano takes a block with twice the room, copies the numbers, and gives the old block back. The limit of 2,097,152 numbers per list goes away. What is left is the memory the program was given; if that is not enough, it stops with status −1, as today.

| | today | then |
|---|--:|--:|
| memory while the compiler compiles itself (M: its real run, with growing calculated along) | 252 MB, 15 blocks at once | **24 MB** |
| extra work for the copies (3.4 million numbers copied in 2,790 million instructions) | – | **about 1 %** (E) |
| longest list in 1 GB (one list, E) | 2 million numbers | 33 million |

## 1. What changes in Spec

**`Spec/Alloc.lean`: nothing.** `memoryNeeded` says how much memory the program needs, and nano reports it as the least amount with which the run does not run out. That definition stays. The number gets smaller by itself.

**`Spec/Top.lean`: one line and one name.**

    today:   inputSmall : input.length ≤ 2 ^ 20

    new:     /-- the longest input the theorems speak about, in bytes; may be raised -/
             def maxInput : Nat := 2 ^ 20
             ...
             inputSmall : input.length ≤ maxInput

The first step keeps the value, so it says exactly the same as today. Raising it is a later step of its own.

* **What depends on the value:** as far as I have read, nano's proofs about a program's input use it only for "the length fits into 64 bits". The same number also stands in the proofs about the text that nano compiles; that is another limit, and it stays (see the trap below). One x86-64 example program has the bound in its own proof. I have not yet built them with another value.
* **How far:** 2^30 is a sensible end. The ARM model has 1 GB of memory for everything, RISC-V has 2 GB.
* **A trap** (closed 2027-01-01, INPUT_SIZE.md: the compiler refuses such a text itself, and the longest input is chosen for each run): the compiler is a program too. Its theorem holds for texts up to 2^20 bytes, but **the compiled compiler does not check that**; today the bound on the input takes care of it. Before the bound is raised, the compiler must refuse longer texts itself. Otherwise it would compile them without a theorem.

**Outside Spec: "a list is full".** The meaning of a program (`Sem`) has a largest length `κC`. I would keep it and set it from 2^21 to 2^28, instead of taking it out of everything. A list of 2^28 numbers takes more than 2 GB, and no machine model has that. So this stop can no longer happen in a run that has enough memory, and that becomes a theorem:

    memoryNeeded compiled input ≤ call.workLength  →  NoCap src input       -- for correctly started runs

| statement | today | then |
|---|---|---|
| headline `nano_theorem` | has the assumption `NoCap src inp` | the same words. Beside it a theorem **without** this assumption. Whether that one becomes the headline is your decision |
| `nano_outcome` (`Main/CleanStop.lean`) | an output has at most `2 ^ 21` bytes | `out.length ≤ call.workLength / 8`. **The old text would be false** |
| `nano_outcome_full` | needs an output block of `2 ^ 21` bytes | needs `call.workLength / 8` bytes |
| status −2, "list full" | can happen | stays in the text, never happens |

So `headline_statements.txt` changes too, in the lines for these two theorems and their forms for each machine. In `Main/Joint.lean` only a comment that names `2^21` changes.

## 2. The allocator

**Blocks** have room for 4, 8, 16, .. numbers, and 16 bytes for length and room, as today. The address of number i in a list stays the same. **One list of free blocks for each size**, 27 in all. Taking a block: the first free one of that size, otherwise new memory. Never a search.

**Neighbours are not joined** in the first version. Then:

* **A program may stop although enough memory is free, in pieces.** Example with 1 GB: a program fills 600 MB with lists of 4 numbers and gives them all back. Then one list grows to 30 million numbers. Its blocks take 512 MB together, the small free blocks do not help, and the program stops.
* **How bad at worst (E, simple argument):** each size never takes more than the most it had in use at one time. So the total is at most 27 times the most that was in use. For the compiler it is 1.45 times (M: 24.3 MB against 16.8 MB).
* **Would joining help?** Often, not in the worst case. For every allocator that cannot move blocks there are programs that need several times the memory in use, growing with the logarithm of the largest block (Robson, 1971; from memory, not looked up). Joining costs a search at each give and a much longer proof. I would leave it out until a real program needs it.
* **The theorem stays honest:** `memoryNeeded` is what *this* allocator needs, pieces included. It does not promise the least possible.
* Growing needs the old and the new block at the same time, so a list with n numbers can take up to 4 times 8n bytes in all.

**Where the 27 list heads lie:** at the bottom of the work block. The word below the heap's top, which is the head of the one list today, then says how far down they are. No register is needed. Links are counted from the bottom, because the top now moves while blocks are free.

## 3. A list that moves while somebody reads it

Today's rule excludes it, for a simple reason: **a reader after a push would see a wrong value already today.** Lean says that the old list has no new number at the end, but in memory it has one. So the rule had to exclude this from the start, and the proof does. A name that is still alive must show the list that Lean says; after the push the block shows another one, so no name for it may be alive.

* `bpush` and `put` may move the list. They use up its name; only the result can be used further.
* `bset` never moves.
* A function that is lent a list cannot push to it. One that is given a list may return another address; the contract for calls (`DefR`) already says "a new list or one that was given".

Tried with today's compiler (M): 7 forms that read an old name after a push (second name, one arm of an `if`, both in one call, through a function, a loop, a pair) are refused. Their 4 correct counterparts are accepted.

What is new to prove: the push itself. Today: "same address, one number more". Then: "same address or a block that was nobody's, and the old one is free".

## 4. Routines by hand, targets, speed, size

* **`take` gets a size.** A routine says how much room it needs and gets at least that. Its proof gets "this block has room for so many numbers" where it has a fixed number today. `give` finds the size in the block. `swap01` should stay as it is, `dot2` names a size, and `app` has to grow its list or be given enough room.
* **Targets:** no new instructions. Growing is one routine in each program. The push itself keeps its length: where it jumps to "full" today, it calls that routine. The registers it needs exist on RISC-V, ARM and x86-64.
* **Speed (E):** about 20 million instructions for copies, 0.7 %, and below 1 % with taking and giving. **I stop and report if it is over 5 %.**
* **Size (E):** about 250 bytes for each program, 2 to 3 KB for the compiler (now 750,572 bytes; warning at 900,000).
* **Start size:** 4, 16 and 64 cost the compiler the same (M: 3.37, 3.35 and 3.30 million numbers copied). 14,355 of its 16,484 lists are given back empty. So 4, which is best for many small lists.

## 5. Steps, each green on its own

| | step | what a user sees | proof lines, new or changed (E) |
|--:|---|---|--:|
| 1 | `maxInput` as a name, same value | nothing; the file in Spec changes | 50 |
| 2 | proofs: each block has its own room; all blocks still equal | nothing, **same bytes** | 1,000 |
| 3 | allocator with sizes; every list still takes the largest | nothing | 800 |
| 4 | growing, start with 4, `κC` = 2^28, new text of `nano_outcome` | far less memory, long lists | 1,500 |
| 5 | theorem "enough memory, so never full", headline form without `NoCap` | one assumption less | 300 |
| 6 | the compiler refuses texts over 2^20 bytes itself; then `maxInput` = 2^30 | long inputs | 300 |

Steps 1 and 6 do not depend on the others. The riskiest is 4: the statement "with enough memory it does not stop" now has to count blocks of different sizes. For comparison: giving lists back changed about 17,000 lines in the same folders.

**Tests with each step**, two thirds of them attacks: values against Lean on three targets; lists of 3, 4, 5, 8, 9, .. numbers and one of more than 2^21; the push that moves in each place where a list can stand; every memory limit from "just too little" to "just enough", because a wrong value there would be the worst mistake; and planted mistakes (copy one number too few, old block given back too early, wrong size at `give`).

**Room for later:** the upper half of the word that holds a block's room stays free for counting users. A block for 4 numbers is a good size for a node of a tree. Nothing of that is built.

## What I need from you

1. The line in `Spec/Top.lean` (`maxInput`).
2. The new text of `nano_outcome` and `nano_outcome_full` with `call.workLength / 8` in place of `2 ^ 21`.
3. Is it all right that neighbours are not joined at first, so that a program may stop although enough memory is free in pieces?
4. Should the headline lose the assumption `NoCap` once step 5 is proved? **Decided (owner, 2026-12-30): `nano_theorem` keeps it, the theorems for the three machines lose it. Done.**

## State

**Step 4 is built: lists grow.** Where: `Nano/Run/AllocCode.lean` (`growT`, 47 words in each program), `Grow.lean` (what it does to memory), `GrowRun.lean`, `PushEV.lean` (the code does that), `Nano/SelfHost/Bridge/PushOk.lean`
(that is the def's push), `TopOk.lean` (for step 5: a list is full only if the heap has 2 GiB). A routine by hand grows its list with `SStarX.grow` (`Nano/Run/HandRules.lean`; example `Nano/Tests/ByHand/App.lean`).

| the compiler compiles the source of dcad9760 (M) | step 2 | step 3 | step 4 |
|---|--:|--:|--:|
| instructions, million | 2,788 | 2,789 | 2,800 (+0.4 %) |
| size of the compiler, bytes | 752,884 | 754,576 | 756,224 |
| least work memory, MB | 252 | 252 | 24 |

A push that fits costs what it did (12 words, the same instructions). A list that grows pays for the moves, so programs with many short lists are slower; instructions against step 2:

| program | step 3 | step 4 |
|---|--:|--:|
| a million pushes to one list | 0 % | +2.7 % |
| lists given and lent (`given.lean`) | +0.1 % | +8.1 % |
| frees in every place (`last_use_rd_len.lean`) | +76 % | +9.2 % |
| two lists, copies, a structure (`places.lean`) | +8 % | +15.6 % |
| 20,000 lists of 3, 9 or 20 numbers (`rounds.lean`) | +13 % | +25.2 % |
| the compiler on a program of 1 KB (its tables grow) | +0.1 % | +8.3 % |

A start with 8 or 16 numbers (prototype) brings `rounds` down by 7 or 15 points and `last_use_rd_len` up by 4 or 7, and a list takes 80 or 144 bytes at least, not 48.

Least memory of a program that makes one small list: 360 bytes, before 16,777,544.

**Tests:** `Testing/nano/memory/grow/test.py` (values of Lean on RISC-V, ARM, also with the compiler of `nano_theorem_dm`, and x86-64, every amount of memory, status -2 is an error) and `grow_planted.py` (18 mistakes, each noticed).

**Not everywhere:** the native ARM generator GenArm still has blocks of one size and stops at 2^21 numbers. The `Nat` trial stops by filling a list; it now pushes 2^28 + 1 numbers, so it stops with -1 when the memory is full, and that takes longer.

**The push tests `room >= length + 1`, not `length < room`:** the ARM encoder (`Nano/Run/NatEnc.lean`) has no "branch if less" over a call, so with the second form the compiler of `nano_theorem_dm` refused every program with a push.
