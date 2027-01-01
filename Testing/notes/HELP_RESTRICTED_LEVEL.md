# Help wanted: the step into the restricted level and back

**This is the part of LeanBox where a mistake would cost the most and where we have a proof the least.** Everything else about the sandbox is proved for our own machine code; this step is assumed (`Crossed`, code/Crossing.lean on `keep_round1_sandbox`) and tested in QEMU. The owner checks it by hand, too. Help from people who know it is welcome.

## What it is
About 200 instructions (`sandbox/ring.S`, x86-64) that load a program's registers, go to ring 3, and take over again when the program asks, fails, or has used up its time.

## Why it is not proved
Kraken, our model of x86-64, has no words for them. ring.S uses about 25 kinds of instructions that it does not know: `iretq`, `mov` to and from cr0, cr2, cr3, cr4, dr7 and the segment registers, `lgdt lidt sgdt sidt ltr str lldt`, `rdmsr wrmsr xsetbv cpuid`, `xsave xrstor fninit`, `popfq verw lfence rdtsc`, `bt bts` (the last two are easy to replace). And the way back is no instruction at all: it is what the processor does by itself at a trap.

## Can it be done with ONE new instruction?
No, but nearly, if we give up the firmware. Three groups:
| | needed | how often |
|---|---|---|
| going down and coming back | `iretq`, and the trap (`int 0x80`, a fault, the timer) | each time |
| other rights for another program | `mov cr3` | each time |
| setting up segments, gates, task state, switches | `lgdt lidt ltr`, cr0, cr4, `wrmsr`, `xsetbv` | once at the start, if nobody changes them afterwards |
Most of the rest is there only because we go back to the firmware after each step and must put its tables back. With our own drivers for screen, keyboard, disk and timer it falls away. The wide registers (`xsave`, `xrstor`, `fninit`) are open: perhaps programs get SSE registers only, saved with ordinary moves.

## Which processor first
| | going down, the trap, memory rights in a model that we have in Lean |
|---|---|
| **RISC-V** (Sail; the model nano is proved against) | all there: `execute_MRET`, `execute_ECALL`, `exception_handler`, `trap_handler`, `pmpCheck`, page tables, control registers |
| ARM (Sail, ARMv9.4-A) | there: `AArch64_ExceptionReturn`, `AArch64_TakeException`, `AArch64_TranslateAddress`; the model is very large. Our main ARM proof uses another, smaller model (DeepMind's) |
| x86-64 (Kraken) | nothing of it |
| x86-64 (sail-x86, shina-lab, MIT) | `iretq`, traps, page tables, control registers, `xsave`; written in Sail, there is no Lean version of it yet. Not by the Sail team; new (2026) |

**Proposal.** 1. RISC-V: the theorem "whatever code runs in user mode, memory outside of its regions stays as it was, and the machine comes back to our address", with PMP in place of page tables, no assumption about the step. Done before in Coq for a simplified RISC-V: arXiv 2306.05128. 2. x86-64: make the step small as above; write the meaning of the few instructions that are left in Lean, each beside the page of the manual, and compare it with sail-x86. 3. ARM last.

## Other work that waits for the owner's specification
Several programs that take turns; messages between them; memory asked for while running, by nano's programs too; who may give rights to whom; devices that write into memory by themselves (IOMMU), before any network or USB; drivers outside of the kernel; several processors. seL4 (GPL-2.0-only) is the pattern for the first four, with credit.

## The smallest version for x86-64 (a sketch of 2026-12-31; not built, not tested, to be checked against the manual line by line)
The owner accepts about a microsecond for each change of program if there are fewer new instructions. Without the firmware between two steps, **7 kinds of instructions and 1 rule** are left:
* once at the start: `lgdt` (segments), `lidt` (gates), `ltr` (task state: our stack for the way up, no ports), `lldt` with 0, `wrmsr` (`syscall` and `sysenter` off, not-executable pages on), `mov` to cr0 and cr4;
* each time: `mov` to cr3, `iretq`; and the rule: what the processor does at `int 0x80`, a fault, or an interrupt out of ring 3.
What falls away: putting back the firmware's tables (`sgdt sidt str`, reading cr0, cr3, cr4); `xsetbv xsave xrstor fninit`, if x87, SSE and AVX are switched off in cr0 and cr4 (a program that uses them is stopped then; with `fxsave` and `fxrstor` SSE and x87 may stay: 2 more); `popfq` (a gate clears all flags that matter but direction, for which there is `cld`; alignment matters only with SMAP); loading ds, es, fs, gs (`iretq` to ring 3 empties those that ring 3 may not have). To look up: whether a base of fs or gs stays behind, debug registers left by the firmware, NMI while the tables change. `verw`, `lfence` and other things against flaws of processors are left out here: they change no result, but leaving them out is a decision of its own.
If the firmware stays in between: `sgdt sidt`, and reading of cr0, cr3, cr4 and cs, more, all of them only to save and to put back.

To check by hand: 1. the five values before `iretq`: cs = 0x23 and ss = 0x1B (their last two bits, 3, are the level), flags without IOPL; 2. each of the 256 gates leads to our code, and only 0x80 may be called from ring 3; 3. the page tables of a program show it its own memory only, with neither tables, gates, task state nor our stack open to ring 3; 4. the pages of these are not writable for it in any second place.
