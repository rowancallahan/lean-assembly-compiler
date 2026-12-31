<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The step into ring 3 and back on x86-64: design

A design with a first version that runs. No part of the sandbox uses it yet; `sandbox/ring.S` is as it was.

| file | |
|---|---|
| `Level.lean` | what the processor does at `iretq` and at a trap; needs no other file; to be checked by hand against the manual |
| `Claims.lean` | the five theorems as statements; the first two are proved |
| `min.S` | the smallest way down and up, as machine code; TEST |
| `run.py`, `compare.lean`, `load.S` | runs `min.S` in QEMU on 9332 cases and compares each result with `Level.lean`; TEST |
| `faults.py` | mistakes planted in `Level.lean`; the comparison must notice them; TEST |

**Sources.** Places in the manual are those of its editions since 2023 (paging is chapter 5 of volume 3A, protection 6, traps 7, tasks 8). In this session I could not open the manual: the network refuses Intel's hosts. The rules are written from memory and checked by the runs in QEMU; **each place below must still be looked up by somebody with the manual**. sail-x86 is not compared: I was not allowed to fetch it. QEMU takes its place for now; it is written by other people than the manual and has its own mistakes.

## 1. The smallest set
It holds if our own drivers replace the firmware for good: then nobody else changes these registers, and nothing is put back.

**Once, at the start**

| instruction | what it does | manual | can it go? |
|---|---|---|---|
| `cli` | No interrupt from a device is taken any more in ring 0. `iretq` switches them on for ring 3, a trap switches them off. So it is needed once, and `sti` never. | 2A, CLI | no: after the firmware they may be on |
| `lgdt` | Loads the address and length of the table of segments. The segments in use stay as they were until they are loaded anew. It is a fault in ring 3. | 2A, LGDT; 3A 3.5.1 | no: ring 3 needs its two segments |
| `lidt` | Loads the address and length of the table of gates. From the next trap on the processor looks there. It is a fault in ring 3. | 2A, LIDT; 3A 7.10 | no: it says where every trap lands |
| `ltr` | Loads the task state segment: address and length are read from the table of segments and kept. The line there is marked as busy. From then on a trap out of ring 3 takes its stack from it, and `in` and `out` look there whether they are allowed. | 2A, LTR; 3A 8.2.4, 8.7 | no: without it a trap out of ring 3 has no stack |
| `lldt` with 0 | Says that there is no local table of segments. A segment number with bit 2 is then a fault. Nothing is read from memory. | 2A, LLDT | only if we believe the firmware has none |
| `wrmsr`, twice | Writes a 64-bit register that is chosen by a number in ecx. EFER := 0xD00: 64-bit mode stays, "not executable" counts, `syscall` is no instruction. SYSENTER_CS := 0: `sysenter` is a fault. | 2D, WRMSR; 3A 2.2.1 | no: with `syscall` on, ring 3 enters ring 0 at an address of the firmware |
| `mov cr0` | 0x80010035: protection and paging on, ring 0 may not write pages that are read only (WP), x87 and MMX are a fault (EM). It is a constant; the old value is not read. | 3A 2.5 | no: WP and EM |
| `mov cr4` | 0x24: page tables of 8-byte entries (PAE), no clock for ring 3 (TSD); all else is off: SSE and AVX (no OSFXSR, OSXSAVE), global pages, PCID, `wrfsbase`, and machine checks, so that one is a certain reset. All old translations are forgotten. If the firmware uses five levels of tables this is a fault: the machine stops. | 3A 2.5 | no |
| `mov dr7` | 0x400: no breakpoints. A breakpoint left by somebody else could make a trap in our own first instructions (CVE-2018-8897). Ring 3 cannot set one. | 3B 18.2.4 | only if we believe that they are off, as after a reset |

**Each time**

| | what it does | manual | can it go? |
|---|---|---|---|
| `mov cr3` | From here on addresses mean what the page tables of this program say. Old translations are forgotten, since there are no global pages and no PCID. Our code, stack, gates and segments must be at the same address in all tables. | 3A 2.5, 5.10.4.1 | not with more than one program |
| `mov` to ds, es, fs, gs | Loads a segment register from the table; in 64-bit mode only the bases of fs and gs count, here 0. Ring 3 may load them itself with numbers of its own choice. | 2B, MOV; 3A 3.4.4 | **not as the sketch hoped**: `iretq` empties only those that ring 3 may *not* have. Without this the next program reads what the last one has put there: a few bits of a secret |
| `iretq` | Takes five numbers from the stack: address, code segment, flags, stack pointer, stack segment. It looks whether both segments exist, are of the right kind, and belong to the new ring; else a fault in ring 0. Then it goes there; interrupts are on if the flags say so. | 2A, IRET; 3A 7.14.3 | no: it is the way down |
| the trap (no instruction) | The processor finds gate n and its code segment; for `int n` of ring 3 the gate must be open to it, else fault 13. It takes our stack from the task state and puts there stack segment, stack pointer, flags, code segment, address, for some faults a code. Then our code runs in ring 0 with interrupts off. | 3A 7.12.1, 7.14 | no: it is the way up |

So: **10 kinds of instructions and one rule**; only three kinds and the rule are used each time. Two of the ten (`lldt`, `mov dr7`) could go if we believe the firmware. Everything else is `mov`, `push`, `pop`, `add`, `jmp`, `cld`, which Kraken has. `min.S` shows that this set is enough: it uses no other (but `popfq` and `pushfq`, to test odd flags).

**What of `ring.S` falls away:** `sgdt sidt str`, reading cr0, cr3, cr4, cs, ss (only to put them back); `cpuid`, `rdmsr`, `bt`, `bts` (constants instead); `xsetbv xsave xrstor fninit` (x87, SSE, AVX off); `popfq` (`cld` is enough: the other flags that a trap leaves do nothing in ring 0 without SMAP); reading cr2 (a fault ends the program, whatever its address); `lfence rdtsc` (time: the timer's interrupts are counted); the second `iretq`.

**Not needed:** `swapgs`: our code uses no gs. `invlpg`: tables change only for a program that does not run, and `mov cr3` comes after it.

**Put off, each a decision of its own**
* **SSE for programs**: `fxsave`, `fxrstor`, bit 9 of cr4, not EM; and on AMD the place of the last x87 instruction must be cleared. 2 more kinds. Without it, C programs must be compiled with `-mno-sse`; the others are stopped at their first such instruction.
* **SMEP, SMAP, UMIP**: a second lock, if our ring 0 code is proved. They need `cpuid`: an old processor does not know them, and setting them is a fault there. Without UMIP ring 3 can read where our tables lie: an address, no secret, but it should be the same at each start.
* **Processor flaws**: `verw`, `lfence`, and BOSS alone in the tables of a program (Meltdown). The last costs no new instruction, only a second `mov cr3` on the way up, and I would keep it.

**What a trap needs besides:** the NMI, the double fault and (if cr4 lets it in) the machine check can come in ring 0, too; they get a stack of their own (IST, a number in the gate) and stop the machine. The list of ports in the task state begins behind its end: so there is no port for ring 3. The timer is the processor's own (local APIC): programmed and answered by plain `mov`, no `in` or `out`.

## 2. The semantics
`Level.lean`, about 180 lines: page tables, segments, `iretq`, the trap, and what is assumed of any other instruction in ring 3 (`Own`). Three answers: a new state, a fault, or `unsaid`: 32-bit code, trap gates, gates to other rings than 0, lines not yet marked as used, addresses that are none. A theorem must show that `unsaid` does not come with our tables.

**Compared with QEMU 8.2** (no KVM). `min.S` runs 9332 cases with one set of tables, in which good and odd segments and gates stand side by side; `compare.lean` reads the very bytes of these tables from QEMU's memory and must foresee number, code, all five numbers on the stack, our stack pointer and our flags. **9124 the same, 0 different, 208 `unsaid`.** 7744 pairs of segments; every flag but TF; each of the 256 gates, from each ring; 132 pieces of ring 3 code that want out, each with interrupts off and on.

What the first runs showed:
* Two places where QEMU does something else than the manual, as I know it: `iretq` with a stack segment that is not present (11 instead of 12), and with a code segment that has L and D. And one that may differ between processors, too: `iretq` to an address that is none. All three are `unsaid` now; so our code must look at the address before `iretq`.
* **One mistake in my first statement:** "the code segment stays the same in ring 3" is not true of the processor. A program can change to any code segment that the table offers (`iretq` in ring 3 did it). It is true if the table offers only one: `Offers`.
* `faults.py` first missed two of 19. Behind the end of the table of segments lay zeros; now good lines lie there. And a `Level.lean` that says nothing at all passed; now the number of `unsaid` must be 208. Since then: 19 of 19.

Left out of the comparison: the flag RF in the numbers on the stack; TF.

## 3. The theorems
In `Claims.lean`, each a definition with our tables (`Good`) and any behaviour of ring 3 code (`P`) in it.

| | says | rests on | |
|---|---|---|---|
| 1 `ClaimUp` | ring 3 stays ring 3 until a trap; a trap lands at one of our 256 addresses, in ring 0, interrupts off, on our stack; no register of rights changes | `Good`, `Own.ring`, `Own.rights` | proved |
| 2 `ClaimLands` | the way up is always open, for every number; `int n` gets through with 128 only, else fault 13 | `Good` | proved |
| 3 `ClaimWrites` | no byte changes but where the page tables let ring 3 write, and 48 bytes of our stack | `Good`, `Own.writes` | statement |
| 4 `ClaimBlind` | two machines that differ only in what ring 3 may not read look the same to it afterwards | `Own.reads`, `Own.writes` | statement |
| 5 `ClaimBack` | `iretq` after a trap leads back to where the program was, with all else the same | `Good`, the two lines for ring 3 | statement |

Still missing for each: tables that meet `Good` (else the theorems could be empty), and tables with one mistake for which the statement is false. `Good` is what nano's `boxgates` and `boxtables` make: their theorems say it of the bytes. 3 and 4 then join with `any_safe` and `any_blind` (`code/Any.lean`), which say for these page tables which bytes that are. `Own` is an assumption; for Kraken's instructions it can be proved, as `kraken_keeps`.

In the end this replaces `Crossed`, the assumption about the whole of `ring.S`, by: `Level.lean` is right about `iretq` and the trap; one line each for the ten instructions; `Own`.

## 4. What stays outside
* **Processor flaws**: Meltdown, L1TF, MDS, Spectre, Zenbleed, Reptar, Downfall, `iretq` to a bad stack (espfix; no 16-bit segment here). Rowhammer.
* **Time**: how long something takes, and what caches keep. `cpuid`, `rdrand`, `rdseed`, `rdpid` work in ring 3 and tell it something of the machine.
* **The firmware**: SMM runs beside everything and sees all memory. What it has left in registers that we do not set: MTRR, PAT, other MSRs, debug and trace units.
* **Other processors**: they must be asleep; nothing here speaks of them.
* **Devices that write into memory by themselves**: a disk controller told a wrong address writes anywhere. Without an IOMMU our driver must be proved.
* **The TLB**: `Level.lean` looks at the tables in memory each time. True only if every change of tables is followed by `mov cr3`.
* **Virtual machines**: AMD's SEV and Intel's TDX change some of these rules.
* Whether the manual is right about the processor.

## 5. Work left
My own time, from what such steps have taken here; the time that the owner needs to check by hand is not in it.

| step | time |
|---|---|
| look up each place in the manual, compare with sail-x86 (both need access) | 1 to 2 hours |
| statements 3, 4, 5; tables that meet `Good`; the counterexamples | 2 to 4 hours |
| the ten instructions as rules; the code of `min.S` without the tests proved on Kraken and `Level.lean` together | 1 to 2 days; the uncertain one: Kraken's memory is flat, here it goes through page tables |
| the sandbox without the firmware: our own keyboard, screen, disk, timer | not estimated; without it this set cannot be used |

If the firmware has to stay for now, the set grows by `sgdt`, `sidt`, `str`, and reading cr0, cr3, cr4, cs, ss; the rules and the theorems stay the same.
