<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A second machine to ask: the x86 model in `rattle`
github.com/anthropics/rattle (Apache-2.0), folder `x86-model`, here at commit 3237c1496: a model of the whole x86 machine in Lean, 61,000 lines. It can be run, and its authors have compared it with real processors: server parts of Intel and AMD, no client parts (`x86/docs/CLAIM.md`). So it says more about a real chip than QEMU does, but not about the owner's.

## 1. Our bytes run on it
`rattle/run.py OUT RATTLE`, after `run.py OUT`. Nothing of the model is copied: our test image goes in as a "Linux kernel" and says its results on the serial port. All 10,849 cases in one run, 20 seconds, as Intel and as AMD.

| | |
|---|---|
| `Level.lean` and the model | **10,559 cases the same, 0 different**, on both; of the other 290 `Level.lean` says nothing. In 264 of the 10,559 a program of ring 3 runs its own code: there only its ring, the flags that it cannot change, and the trap at its end are compared |
| the start of `min.S` | goes through: `lgdt lidt wrmsr`, cr4, cr0, cr3, `ltr lldt`, dr7, ds es fs gs. `ltr` marks its line, and nothing else of our tables changes |
| with SMEP and SMAP on | all 2,925 cases for ring 3 end as without |
| `way.S` itself, as it is (`rattle/way.py OUT RATTLE`, ten seconds) | from reset through `once`, down, and back from 4 traps, with all registers and flags (AC is 1 in the program); registers, marks and tables as `Good` says |
| the same with a mistake: our own page is open to ring 3 | the next instruction behind the second `mov cr4` stops the machine. Without SMEP and SMAP all would go on |

So every rule of `Level.lean` for `iretq`, a trap and the segment loads that these cases touch is as on this model. That is a test, not a proof. In `way.S` four traps are tried, not each one.

## 2. SMEP and SMAP, proved in 25 lines
`rattle/Guard.lean`. With paging on, whatever lies in the page tables and in the cache of old entries:
* `smep`: if ring 0 fetches code and gets a real address, it is from a page that ring 3 may not use;
* `smap`: the same for reading and writing while AC is 0, and for what the processor reads and writes by itself.

It needs one module of the model, `X86.Proofs.Paging`, which our version of Lean compiles as it is; no line had to be ported. Axioms: `propext`, `Quot.sound`. The file is under both licences and stands apart: nothing in `Level.lean` or the proofs of the sandbox depends on it. What it does **not** say: that a whole step of our code goes on as before with the switches on. That is tested in 1; and that no page our code touches is open to ring 3 is proved for the page tables of `Level.lean` (`own_pages`).

## 3. Where they disagree
**QEMU and this model**, for the same case (numbers for Intel):
* 9,667 times only the bit RF in the flags that a fault puts on the stack: 1 on the model, as in the manual (3B, 20.3.1.1), 0 in QEMU. The comparison with `Level.lean` leaves RF out; `armed` in `sail/Whole.lean` puts it in.
* 107 times only EXT, bit 0 of the error code: 1 on the model, 0 in QEMU. **In 27 of them `Level.lean` speaks, and has the 1.** These are the only cases where it takes the model's side against QEMU. The other 80 are free code in ring 3.
* 165 times something else. `Level.lean` takes no side in any of them: it says nothing (135); or the case is free code in ring 3, where it does not say which fault comes (18); or only RF differs, or the stack segment that an earlier case has left, which the comparison takes from the run (12).

**What the 165 are**, for a try on the real machine. Our code does none of this; a program in ring 3 can do the last group.

| How many | What | The model | QEMU |
|---|---|---|---|
| 84 | `iretq` to a code segment with L and D both 1 | fault 13 with the segment's number, in ring 0 | goes there |
| 26 | `iretq` to ring 0, 1 or 2 with an empty stack segment of another ring (18), and the case after it (8) | Intel: fault 13; AMD goes there | goes there |
| 5 | `iretq` to a stack segment that is not present | fault 12 | fault 11 |
| 12 | `iretq` to an address that is not canonical | fault 13 in ring 0 | goes to ring 3, and faults there |
| 12 | `iretq` with VIF or VIP in the flags | they are loaded | they are dropped |
| 4 | `iretq` with RF in the flags, then `int 0x80` | RF is 0 again after one instruction | RF stays |
| 4 | a gate whose address is not canonical | fault 13, still outside | goes there, and faults in ring 0 |
| 18 | ring 3, nine cases, each twice: `int1`; `sysenter`; `xsetbv`; using (2) and jumping to an address that is not canonical; `lock` before `mov`; `xbegin`; a far return to a segment with L and D | trap 1; 13; 6; 13; 13; 6; 6; 13 at the `retfq` | 6; 6; 13; 14; 14; goes on; goes to its way out; goes there |

For the sandbox the fourth row counts most: an `iretq` that faults in ring 0, on the way down. `Level.lean` says nothing there, and our code never loads such an address. The last row is what a program can do by itself; on both machines it comes back to our code through a trap.

**sail-x86 and this model:** no difference found in a step that we have proved and these cases touch: `Level.lean` agrees with both. Our proofs about sail-x86 speak only of what `Level.lean` allows, so this is no comparison of the two. One question from the manual is answered: a gate that leads to a segment which is not 64-bit gives fault 13 with the number of the *segment*, here as in sail-x86 and `Level.lean`; the text of 3A, 7.14.1 says the gate.

**One more voice for a find of ours:** its list of open results has "a move from or to a control register keeps the flags" as a thing that software may not count on. `Level.lean` keeps them; our code does not look.

## What did not work
Their runner for Linux programs does not compile with our Lean (4.35.0-rc3; it wants 4.33.1). We need only the whole machine, so `rattle/Main.lean` starts that alone.
