<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `way.S` in the running LeanBox, with the firmware: what is added
A plan; nothing of it is built. `ring.S` changes worlds at each way into ring 3. Here **our world is the usual one** (our gates, segments, task state, cr0, cr4), and only a call of the firmware leaves it. So what the firmware needs is no longer in the way into ring 3 and back.

## 1. In the proved part: the way into ring 3 and back
Today's 10 kinds, and:

| new | why | how often | sail-x86 | Kraken |
|---|---|---|---|---|
| `xsetbv` | x87, SSE and AVX on, no more | once, and after each call of the firmware | yes | no |
| `xsave`, `xrstor` | programs use AVX (nano's tools that divide do, and programs for Linux), and an interrupt can come anywhere | each way | yes, long | no |
| `fninit` | on AMD `xrstor` may leave the address of the last program's last x87 instruction | each way | yes | no |
| `verw` | clears buffers of some processors. No model can show what it is for, only that it harms nothing | each way down | yes | no |

`mov cr3` is one of the 10, but is now used at each way: into the tables of the program, and back. The rest is what Kraken has (`mov push pop lea cld`, `rep movs` for the context). cr0 becomes 0x80010033 (no EM), cr4 0x340624 (and OSFXSR, OSXMMEXCPT, OSXSAVE): both are constants in the proofs and change there.
`popfq` is not needed: `cld` does for us, and the firmware gets its flags from `iretq`. cr2 is not read. **Without `verw`, 14 kinds; with it, 15.**

## 2. Around a call of the firmware: trusted
Out: our world off, the firmware's on. Back: the other way round. All of this lies in one place, the gate, and no other code jumps there.

| | instructions | sail-x86 | Kraken |
|---|---|---|---|
| once, at the start: what does the firmware have? | `mov` from cr0, cr3, cr4, cs, ss; `sgdt sidt str` | yes | no |
| once: can the processor do what we need, and what else can be switched off (transactions, `umwait`, `cpuid`)? | `cpuid rdmsr wrmsr` | yes, but what `cpuid` says is a setting of the model | no |
| out | `lgdt lidt`, `mov` to cr4 cr3 cr0, ds es fs gs, `iretq` into its code segment, `sti` | yes | no |
| the call | `call rax`; for an interrupt in ring 3: `int n; ret` | yes | `call` and `ret` |
| back | `cli`; what it has changed is read again for the next call (`sgdt sidt`, `mov` from cr0 cr3 cr4); then our constants: `lgdt lidt`, `mov` to cr0 cr4 cr3, `xsetbv`, `wrmsr` (EFER, sysenter), `ltr`, `lldt`, `mov dr7` | yes | no |
| the clock | `rdtsc`. Each interrupt of the timer goes to the firmware anyway, so the clock is read here and not in part 1 | yes | no |

**What is assumed of part 2**, and nothing more: it comes back with our world as `once` leaves it, and our memory and the disks as `Reply` and `Gives` say. The way back is nearly the code of `once`; what is proved of `once` then holds for it, too, if the firmware's tables lead our addresses to themselves (`Firmware`, as today).

## 3. What gets worse or better
* Each call of the firmware costs about twelve more slow instructions; into ring 3 and back costs fewer than today.
* `ltr` marks the task state as busy, so after a call that byte must be made free again before the next `ltr`. That write is part 2's.
* An NMI while the firmware runs is the firmware's; in our world it stops the machine.

## 4. Open
* Does the page of BOSS belong to ring 0 in the base's own tables, as SMEP and SMAP want? Those of a program: proved (`own_pages`). The base's are copied in part from the firmware: to be looked at first.
* `xsave` and `xrstor` in sail-x86 are about 1000 lines. Needed of them is only: they write nothing but their 832 bytes, and the wide registers afterwards depend on these bytes alone. This is the largest unknown.
