<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `way.S` in the running LeanBox
It runs since 2027-01-01, in place of `ring.S`. What is around it is `sandbox/around.S`, and that is trusted: tested, not proved.

| | where | proved? |
|---|---|---|
| 1 | `enter` in around.S: note what the firmware has; its page tables on; the program's extra registers (x87, SSE, AVX) in; the 22 numbers of the program onto our stack | no |
| 2 | **`once`, `load`, `iretq` in way.S**: marks, `lgdt lidt`, `wrmsr` twice, cr4 cr0 cr3 cr4, `ltr lldt`, dr7, ds es fs gs, 15 registers, ring 3 | `start_way` |
| 3 | the program runs | `Own`: believed of the processor |
| 4 | **the trap, 256 pieces, `save` in way.S** | `up_way` |
| 5 | `leave` in around.S: the 22 numbers and the extra registers into the context; the marks out of our segments; the firmware's world on | no |

The bytes of way.S lie in the image as they are; only behind `save`, where way.S is empty, stands our jump to `leave`. `sandbox/build.sh` compares that each time.

**Why `once` at each way, and not once.** The firmware is called between any two ways, and it wants its own cr0, cr3, cr4, tables and gates. So our world must be built again each time anyway, and `once` is the proved way to do it. Nothing of way.S had to be split, and the base did not change, but for one number. Cost: about ten slow instructions, as with ring.S. When the drivers are ours, `once` can run once.

## What the firmware adds to the 10 kinds: all of it in 1 and 5
| | instructions | sail-x86 | Kraken |
|---|---|---|---|
| what does the firmware have? | `mov` from cr0 cr3 cr4 cs ss; `sgdt sidt` | yes | no |
| at the start: what has this processor? | `cpuid rdmsr`, `str` | yes | no |
| its world again | `lgdt lidt`, `mov` to cr4 cr3 cr0 ds es fs gs, `iretq` into its code segment | yes | no |
| its handler for an interrupt that came in ring 3 | `int n; ret` | yes | no |
| the clock | `lfence rdtsc` | yes | no |

And four more there that are not for the firmware: `xsetbv`, `xsave`, `xrstor`, `fninit` for the program's extra registers, and `verw`; sail-x86 has them, Kraken does not. **None of them is in the proved part.** So the 1000 lines of `xsave` and `xrstor` in sail-x86 need not be proved; believed is one line: *the extra registers go into the context and come back, and nobody else sees them.*

## What is new in way.S
* cr0 without EM: programs use SSE and AVX.
* The second cr4 comes from r14, one of 16 numbers (`cr4s`): so LeanBox still runs on processors without SMAP, SMEP or UMIP, and uses them where they are.
* An NMI or a hardware error in our own code or in ring 3 **halts the machine without a word** (pieces 2, 8, 18). With ring.S it was STOP on the screen, or a reset.

## Not done
* That 1 hands over what `start_way` asks for (`Firmware`, `Placed`, `Stopped`, `plain`) is not proved and not tested as a whole.
* That the two theorems and `Own` together give `Passes`, the assumption under `kraken_never`, is the next proof.
* An instruction pointer that is no address would make `iretq` a fault in ring 0. So `enter` copies bit 47 into the bits above it: then it is always an address. Not tried with a program that has one.

## around.S, to check by hand: 155 instructions in 15 groups
"Planted": a mistake put there by `sandbox/faults.py` is noticed by the test named. "No": nothing would notice it.

**`enter`, before way.S (78)**

| what it does | what would go wrong | what would notice |
|---|---|---|
| has the firmware changed cr4 since the start? Then it gives up | we would put back a wrong cr4 | no |
| `xsetbv` 7: x87, SSE, AVX and no more | ring 3 has registers that nobody saves, so one program could read another's | no |
| copies the context (1024 bytes) to BOSS | the program goes on with wrong registers | `keep` |
| the firmware's page tables on | `once` would see our memory twice; its theorem does not hold then | planted for the way back: `rounds` with 2700 MB |
| notes cr0 cr3 cr4, tables, gates, cs, ss of the firmware | the firmware fails later | every test: nothing would run on |
| cr0; cr4 without SMEP, SMAP and global pages; `fninit`; `xrstor`: the program's extra registers | wrong numbers; or **those of the program before** | `keep`; the second case: `left`, `clean` |
| flags to 2; 7 numbers onto the stack: ss, rsp, flags, cs, rip, 0, 0. cs and ss are constants; of the flags only harmless ones; rip is made an address | **with another cs or IOPL a program would have rights of ring 0** | hostile programs `iopl`, `irfl`, `ircs`; planted: the direction flag |
| 15 registers onto the stack | the program goes on with wrong registers | planted: `keep` |
| tells `once` where things lie: page tables, segments, gates, stack, cr4 | **with the tables of another process it would run in that one's memory** | planted: the clock in cr4; the tables: `around`, `obey.py` |
| `verw`, and the jump to `once` | data left in buffers of the processor | no: it cannot be seen |

**`leave`, behind `save` (77)**

| what it does | what would go wrong | what would notice |
|---|---|---|
| 21 numbers from the stack into the context | wrong registers; a wrong number of the trap: `sys` takes a fault for a request | `keep`, all tests |
| flags to 2; cr2; the clock | copies go backwards; the time limit does not hold | `keep`; `loop` |
| `xsave`, `fninit`, `xrstor` of a clean state | wrong numbers for the program; ours depend on what it did | planted: `keep` |
| takes the 5 marks out of the segments | the memory is not as the proofs say | planted twice: `obey.py` |
| the firmware's cr4 cr3 cr0, tables, gates, segments; `iretq` into its cs; our tables; the context back into the window | the firmware fails, or its interrupts do | planted: `rounds`; every test |

**How an NMI or a hardware error looks:** the screen stays as it is, and no key answers. Only the power switch helps. `sweep.py` tries both at each of the 240 instructions of the way: the machine halts or resets, and never goes on.
