<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A second machine to ask: the x86 model in `rattle`
github.com/anthropics/rattle (Apache-2.0), folder `x86-model`, here at commit 3237c1496: a model of the whole x86 machine in Lean, 61,000 lines. It can be run, and its authors have compared it with real processors: server parts of Intel and AMD, no client parts (`x86/docs/CLAIM.md`). So it says more about a real chip than QEMU does, but not about the owner's.

## 1. Our bytes run on it
`rattle/run.py OUT RATTLE`, after `run.py OUT`. Nothing of the model is copied: our test image goes in as a "Linux kernel" and says its results on the serial port. All 10,849 cases in one run, 20 seconds, as Intel and as AMD.

| | |
|---|---|
| `Level.lean` and the model | **10,559 cases the same, 0 different**, on both; of the other 290 `Level.lean` says nothing |
| the start of `min.S` | goes through: `lgdt lidt wrmsr`, cr4, cr0, cr3, `ltr lldt`, dr7, ds es fs gs. `ltr` marks its line, and nothing else of our tables changes |
| with SMEP and SMAP on | all 2,925 cases for ring 3 end as without |

So every rule of `Level.lean` for `iretq`, a trap and the segment loads that these cases touch is as on this model. That is a test, not a proof. `way.S` itself has not been run on it yet.

## 2. SMEP and SMAP, proved in 25 lines
`rattle/Guard.lean`. With paging on, whatever lies in the page tables and in the cache of old entries:
* `smep`: if ring 0 fetches code and gets a real address, it is from a page that ring 3 may not use;
* `smap`: the same for reading and writing while AC is 0, and for what the processor reads and writes by itself.

It needs one module of the model, `X86.Proofs.Paging`, which our version of Lean compiles as it is; no line had to be ported. Axioms: `propext`, `Quot.sound`. The file is under both licences and stands apart: nothing in `Level.lean` or the proofs of the sandbox depends on it. What it does **not** say: that a whole step of our code goes on as before with the switches on. Tested in 1.

## 3. Where they disagree
**QEMU and this model**, for the same case (numbers for Intel):
* 9,667 times the bit RF in the flags that a fault puts on the stack: 1 on the model, as in the manual (3B, 20.3.1.1), 0 in QEMU. `Level.lean` takes these flags as they go to the stack; `armed` in `sail/Whole.lean` puts RF in.
* 107 times EXT, bit 0 of the error code: 1 on the model. `Level.lean` has it so; QEMU was known to leave it 0.
* 165 times something else, of which `Level.lean` has the model's side or says nothing. Among them: `iretq` to ring 0 with an empty stack segment whose ring is another one is a fault on Intel and goes on AMD; `Level.lean` says "processors differ" there, and the two runs show just that.

**sail-x86 and this model:** no difference found in a step that we have proved and these cases touch: `Level.lean` agrees with both. Our proofs about sail-x86 speak only of what `Level.lean` allows, so this is no comparison of the two. One question from the manual is answered: a gate that leads to a segment which is not 64-bit gives fault 13 with the number of the *segment*, here as in sail-x86 and `Level.lean`; the text of 3A, 7.14.1 says the gate.

**One more voice for a find of ours:** its list of open results has "a move from or to a control register keeps the flags" as a thing that software may not count on. `Level.lean` keeps them; our code does not look.

## What did not work
Their runner for Linux programs does not compile with our Lean (4.35.0-rc3; it wants 4.33.1). We need only the whole machine, so `rattle/Main.lean` starts that alone.
