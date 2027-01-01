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
* An instruction pointer that is no address would make `iretq` a fault in ring 0; then the machine stops. Not tried.
