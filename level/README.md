<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The step into ring 3 and back on x86-64: design

A design with a first version that runs. `way.S` runs in LeanBox, with `sandbox/around.S` around it (`AROUND.md`).

| file | |
|---|---|
| `Level.lean` | what the processor does at `iretq`, at a trap, and at the instructions of the start; needs no other file; to be checked by hand against the manual |
| `Down.lean` | the five statements, and their proofs for our tables |
| `Example.lean` | tables and a processor that meet the assumptions; for each statement tables with one mistake, for which it is false |
| `check.sh` | checks these three; the main statements are pinned in `pins/level.says` |
| `Tool.lean`, `real.lean`, `real.sh` | the tables that nano's `boxtables` and `boxgates` make are `Good`, once our code has set the marks; and one run of the two compiled programs, TEST |
| `Known.lean` | `Own` proved for the instructions that Kraken knows |
| `Around.lean`, `Flat.lean` | Kraken's flat memory and our page tables agree |
| `way.S`, `Way.lean`, `way.py` | our own code: the pieces, saving, loading, and all that is done once, with the marks; the same bytes in Lean; do they agree? |
| `Forms.lean`, `Slice.lean`, `Ring0.lean`, `Trip.lean`, `Marks86.lean`, `Ready.lean` | the proofs about it |
| `Stop.lean` | an NMI stops the machine, whenever it comes |
| `Launch.lean`, `Begin.lean` | the whole start, from the firmware into ring 3; and a machine for which all of it holds |
| `runs.sh` | checks the last five lines |
| `trip.S`, `trip.py`, `values.lean` | the bytes of `way.S` in QEMU, from the firmware on; an NMI; wrong values for the registers of the start; TEST |
| `BETWEEN.md` | the plan for the code between up and down |
| `BYHAND.md` | each instruction, to be checked with the manual |
| `min.S` | the smallest way down and up, as machine code; TEST |
| `rattle/`, `RATTLE.md` | the same cases, and `way.S` itself, on a model of x86 that was compared with real processors; SMEP and SMAP there |
| `run.py`, `compare.lean`, `load.S` | runs `min.S` in QEMU on 10849 cases and compares each result with `Level.lean`; TEST |
| `faults.py` | mistakes planted in `Level.lean`; the comparison must notice them; TEST |

**Sources.** Places in the manual are those of its editions since 2023 (paging is chapter 5 of volume 3A, protection 6, traps 7, tasks 10 (8 before edition 093)). The rules were written from memory, without the manual, and checked by the runs in QEMU. Since then `iretq` and the trap are proved to be those of sail-x86 (`sail/README.md`), and the places for all that remains are looked up in edition 093: the short list at the top of `BYHAND.md`. **The other places below are still from memory.**

## 1. The smallest set
It holds if our own drivers replace the firmware for good: then nobody else changes these registers, and nothing is put back.

**Once, at the start**

| instruction | what it does | manual | can it go? |
|---|---|---|---|
| `cli` | No interrupt from a device is taken any more in ring 0. `iretq` switches them on for ring 3, a trap switches them off. So it is needed once, and `sti` never. | 2A, CLI | no: after the firmware they may be on |
| `lgdt` | Loads the address and length of the table of segments. The segments in use stay as they were until they are loaded anew. It is a fault in ring 3. | 2A, LGDT; 3A 3.5.1 | no: ring 3 needs its two segments |
| `lidt` | Loads the address and length of the table of gates. From the next trap on the processor looks there. It is a fault in ring 3. | 2A, LIDT; 3A 7.10 | no: it says where every trap lands |
| `ltr` | Loads the task state segment: address and length are read from the table of segments and kept. The line there is marked as busy. From then on a trap out of ring 3 takes its stack from it, and `in` and `out` look there whether they are allowed. | 2A, LTR; 3A 10.2.4, 8.7 | no: without it a trap out of ring 3 has no stack |
| `lldt` with 0 | Says that there is no local table of segments. A segment number with bit 2 is then a fault. Nothing is read from memory. | 2A, LLDT | only if we believe the firmware has none |
| `wrmsr`, twice | Writes a 64-bit register that is chosen by a number in ecx. EFER := 0xD00: 64-bit mode stays, "not executable" counts, `syscall` is no instruction. SYSENTER_CS := 0: `sysenter` is a fault. | 2D, WRMSR; 3A 2.2.1 | no: with `syscall` on, ring 3 enters ring 0 at an address of the firmware |
| `mov cr0` | 0x80010033: protection and paging on, ring 0 may not write pages that are read only (WP); x87, SSE and AVX run (EM and TS off). It is a constant; the old value is not read. | 3A 2.5 | no: WP |
| `mov cr4` | 0x24: page tables of 8-byte entries (PAE), no clock for ring 3 (TSD); all else is off: SSE and AVX (no OSFXSR, OSXSAVE), global pages, PCID, `wrfsbase`, and machine checks, so that one is a certain reset. All old translations are forgotten. If the firmware uses five levels of tables this is a fault: the machine stops. | 3A 2.5 | no |
| `mov dr7` | 0x400: no breakpoints. A breakpoint left by somebody else could make a trap in our own first instructions (CVE-2018-8897). Ring 3 cannot set one. | 3B 20.2.4 | only if we believe that they are off, as after a reset |

**Each time**

| | what it does | manual | can it go? |
|---|---|---|---|
| `mov cr3` | From here on addresses mean what the page tables of this program say. Old translations are forgotten, since there are no global pages and no PCID. Our code, stack, gates and segments must be at the same address in all tables. | 3A 2.5, 5.10.4.1 | not with more than one program |
| `mov` to ds, es, fs, gs | Loads a segment register from the table; in 64-bit mode only the bases of fs and gs count, here 0. Ring 3 may load them itself with numbers of its own choice. It must be a real segment (0x1B), not 0: with 0 older AMD processors keep the old base of fs and gs. | 2B, MOV; 3A 3.4.4 | **not as the sketch hoped**: `iretq` empties only those that ring 3 may *not* have. Without this the next program reads what the last one has put there: a few bits of a secret |
| `iretq` | Takes five numbers from the stack: address, code segment, flags, stack pointer, stack segment. It looks whether both segments exist, are of the right kind, and belong to the new ring; else a fault in ring 0. Then it goes there; interrupts are on if the flags say so. | 2A, IRET; 3A 7.14.3 | no: it is the way down |
| the trap (no instruction) | The processor finds gate n and its code segment; for `int n` of ring 3 the gate must be open to it, else fault 13. It takes our stack from the task state and puts there stack segment, stack pointer, flags, code segment, address, for some faults a code. Then our code runs in ring 0 with interrupts off. | 3A 7.12.1, 7.14 | no: it is the way up |

So: **10 kinds of instructions and one rule**; only three kinds and the rule are used each time. Two of the ten (`lldt`, `mov dr7`) could go if we believe the firmware. Everything else is `mov`, `push`, `pop`, `add`, `jmp`, `cld`, which Kraken has. `way.S` shows that this set is enough, with `hlt` for an NMI: it uses no other.

**What of `ring.S` falls away:** `sgdt sidt str`, reading cr0, cr3, cr4, cs, ss (only to put them back); `cpuid`, `rdmsr`, `bt`, `bts` (constants instead); `xsetbv xsave xrstor fninit` (x87, SSE, AVX off); `popfq` (`cld` is enough: the other flags that a trap leaves do nothing in ring 0 without SMAP); reading cr2 (a fault ends the program, whatever its address); `lfence rdtsc` (time: the timer's interrupts are counted); the second `iretq`.

**Not needed:** `swapgs`: our code uses no gs. `invlpg`: tables change only for a program that does not run, and `mov cr3` comes after it.

**The second `mov cr4`**, behind `mov cr3`, takes its number from r14. It may be one of 16 (`cr4s`, Down.lean): 0x40624 (PAE, no clock for ring 3, and what SSE and AVX need), and as the processor has them: machine checks as the firmware has them, UMIP, SMEP, SMAP. With the last two ring 0 may not run, read or write a page of ring 3; our code never does (`own_pages`). Why not at once: the firmware may have marked its own pages so, and the next byte would be a fault. `begin` in sandbox/around.S chooses the number.
**This code runs in LeanBox**, byte for byte, at each way into ring 3 and back; what is around it: `AROUND.md`.

**Put off.** The coordinator has decided for now: neither SSE nor UMIP at first; the owner may change it
* **AVX for ring 0 cannot be put off** (found while planning `BETWEEN.md`): nano's compiled programs, `sys` among them, divide with `vmovq`; with the cr0 and cr4 above each one is a fault. See there.
* **SSE for programs**: `fxsave`, `fxrstor`, bit 9 of cr4, not EM; and on AMD the place of the last x87 instruction must be cleared. 2 more kinds. Without it, C programs must be compiled with `-mno-sse`; the others are stopped at their first such instruction.
* **UMIP**: it needs `cpuid`: an old processor does not know it, and setting it is a fault there. Without UMIP ring 3 can read where our tables lie: an address, no secret, but it should be the same at each start.
* **Processor flaws**: `verw`, `lfence`, and BOSS alone in the tables of a program (Meltdown). The last costs no new instruction, only a second `mov cr3` on the way up, and I would keep it.

**What a trap needs besides:** the list of ports in the task state begins behind its end: so there is no port for ring 3. The timer is the processor's own (local APIC): programmed and answered by plain `mov`, no `in` or `out`.

### An NMI stops the machine, whenever it comes
Our code runs with interrupts off and, by its proofs, makes no fault. What can still come in ring 0 is the NMI (2). The double fault (8) needs a fault first; machine checks (18) are off in cr4, one would be a reset. The coordinator has decided: these three end everything, **out of ring 3 as well**. The pieces 2, 8 and 18 are `hlt` and a `jmp` back to it. The owner may choose otherwise later: a machine whose firmware uses NMIs, as some watchdogs do, stops.

**No stack of its own** (IST): nano's gates and `Good` say `ist = 0`. So in ring 0 the processor stays on the stack that is there. **48 bytes are reserved for it below S - 176**: in our code rsp lies between S - 176 and S - 40, a multiple of 8. The processor rounds it down to a multiple of 16; S - 176 is one, so it never gets below that; then it puts 40 bytes there, 48 with a code (only 8 has one). So nothing lies lower than S - 224.

Proved (`Stop.lean`): `stop_inside`: at each `Moment` such a trap leads to the loop, changes nothing but bytes between S - 224 and rsp, and from there nothing else ever runs, no `iretq` (`Halted`). `up_way`, `down_way` and `round_trip` say that each moment on their way is a `Moment`. The code in between, not written yet, must keep `Moment`, too. `stop_outside`: the same out of ring 3.

**Not covered: the start.** In `once` an NMI goes, before `lidt`, to the firmware; between `lgdt` and `lidt` to the firmware's gates with our segments: probably a reset; after `lidt` to our loop, if rsp is ours. No proof speaks of it. Nor of the SMI, which the firmware handles.

## 2. The semantics
`Level.lean`, about 280 lines: page tables, segments, `iretq`, the trap, and what is assumed of any other instruction in ring 3 (`Own`). Three answers: a new state, a fault, or `unsaid`: 32-bit code, trap gates, gates to other rings than 0, lines not yet marked as used, addresses that are none. A theorem must show that `unsaid` does not come with our tables.

**Compared with QEMU 8.2** (no KVM), a test. `min.S` runs 10849 cases with one set of tables, in which good and odd segments and gates stand side by side; `compare.lean` reads the very bytes of these tables from QEMU's memory and must foresee number, code, all five numbers on the stack, our stack pointer and our flags. **10532 the same, 27 different in one known bit, no other different, 290 `unsaid`.** 7744 pairs of segments; loading ds, es, fs, gs with 92 numbers in each of the four rings; every flag but TF; each of the 256 gates, from each ring; real faults, three of them through bad gates; 132 pieces of ring 3 code that want out, each with interrupts off and on.

**Compared with sail-x86 by reading, by the coordinator** (`exec_iret`, `deliver_exception_ia32e`; state d0c2b95e5). The good paths agree. Four differences, none of which can come with `Good` tables:
1. *My mistake:* the bit EXT. If the delivery of a trap fails that the program has not asked for, bit 0 of the code is 1. My runs began every trap with `int n` and could not show it. `Level.lean` has it now. QEMU never sets it, in all 27 new cases; the manual, as I remember it, and sail-x86 do. So this rule rests on reading only: the test speaks against it.
2. `iretq` to ring 0 to 2 with an empty stack segment whose low bits are not the new ring: Intel a fault, AMD goes on. Now `unsaid`.
3. and 4. A code segment that is not present and also not a proper 64-bit one: which fault comes first. Now `unsaid`.

What else the runs showed:
* Two places where QEMU does something else than the manual: `iretq` with a stack segment that is not present (11 instead of 12), and with a code segment that has L and D. And one that may differ between processors, too: `iretq` to an address that is none. sail-x86 agrees with the manual in all three. They are `unsaid`; so our code must look at the address before `iretq`.
* **A mistake in my first statement:** "the code segment stays the same in ring 3" is not true of the processor. A program can change to any code segment that the table offers (`iretq` in ring 3 did it). It is true if the table offers only one: `Offers`.
* `faults.py` first missed two of 19. Behind the end of the table of segments lay zeros; now good lines lie there. And a `Level.lean` that says nothing at all passed; now the numbers of `unsaid` and of EXT must be the known ones. Since then all: 24 of 24.
* **The start** (`trip.py`): 34 values for cr0, cr4 (both times), EFER, `ltr`, dr7. For 23 QEMU does what `Level.lean` says. **For 11 wrong values `Level.lean` says fault, as I remember the manual, and QEMU lets them pass**: cr0 without paging or protection, or NW alone, cr4 without PAE, bits above 31, EFER without LME, `ltr` with 0. The coordinator has compared all ten with sail-x86, **by reading**: there each is fault 13 with code 0, too. So these rules rest on two sources, but on no test; the places in the manual are still to be looked up. None of these values is ours. Two corners of `ltr` with a line that is not present, where Intel and AMD or the two sources differ, are `unsaid`.

Left out of the comparison: the flag RF in the numbers on the stack; TF.

### What the processor writes by itself
**A gap in my first version, found by the coordinator:** the marks in the page tables. With them, `Own.writes` was false of a real processor. The list, from memory, to be looked up in the manual:

| | what it writes | here |
|---|---|---|
| page tables | "accessed", bit 5, in each entry it uses; "dirty", bit 6, in the last one at a write (3A, 5.8) | `quiet` in `Level.lean`; `Good` asks that both are 1 before: then it writes nothing |
| segments | "accessed", bit 40, when a line is loaded (3A, 3.4.5.1) | `marked`; `Good` asks that they are 1 |
| task state | "busy", at `ltr` (3A, 10.2.2) | `loadTask`: once, at the start; `Good` says nothing of this line |
| our stack | five or six numbers at each trap (3A, 7.14.2) | `trap`; statement 3 names the 48 bytes |
| shadow stack, and marks on it | if CET is on in cr4 | cr4 is a constant: off |
| lists for debugging and tracing: BTS, PEBS, Processor Trace; the table of hardware feedback; user interrupts | where some MSR points, if it is switched on; user interrupts by cr4 | cr4: off. **The MSRs: we trust that the firmware has left them off** (section 4) |
| state saved for SMM, for virtual machines, for SGX | memory of the firmware or the hypervisor | outside (section 4) |

QEMU, seen by `run.py`: without the marks it writes just these: bit 5 where it has read, bits 5 and 6 where it has written, nothing in entries that nobody used, and "busy". With the marks it writes nothing into the page tables, and all results are the same, byte for byte.

**Bits that must be 0** (3A, 5.5.4): the processor raises a fault, `walk` does not know them. Our tables have none: `quiet` asks for it, too, up to the number of address bits of this processor (`phys`).

## 3. The theorems
In `Down.lean`, each a definition with the tables `G` as a parameter. All five are proved for tables that are `Good`.

| | says | rests on |
|---|---|---|
| 1 `ClaimUp` | at each moment of any run: ring 3, or just landed at one of our 256 addresses, in ring 0, interrupts off, on our stack; no register of rights has changed, nor a byte of our code at these addresses | `Good`, `Own.ring`, `Own.rights`, `Own.writes` |
| 2 `ClaimLands` | the way up is always open, for every number; `int n` gets through with 128 only, else fault 13 | `Good` |
| 3 `ClaimWrites` | in any run no byte changes but where the page tables let ring 3 write, and 48 bytes of our stack | `Good`, `Own.rights`, `Own.writes` |
| 4 `ClaimBlind` | two machines that differ only in what ring 3 may not read are so again after any number of instructions | `Good`, all of `Own` |
| 5 `ClaimBack` | a trap and then `iretq`: the program goes on at the address that the trap was given, with the same flags, stack pointer, segments, registers | `Good`; flags that `iretq` can load, a good address, no error code |

A run is one stay in ring 3: it ends with the first trap. What our code does between a trap and `iretq` is not in it.

**Not empty** (`Example.lean`): `good_there`, tables that meet `Good`; `demo_own`, a processor that meets `Own`, with an instruction that reads and one that writes. **Each can be broken**, by the same tables with one number changed:

| | the mistake | what happens |
|---|---|---|
| 1 | gate 14 leads to a page of ring 3 | the program's own code runs in ring 0 |
| 2 | gate 14 is not there; or gate 13 is open to ring 3 | a page fault does not find its way; the program plays the fault 13 |
| 3 | another stack in the task state | the trap writes there |
| 4 | the page tables of ring 3 lie in a page that it can write | it writes one byte, and then reads a secret |
| 5 | the stack segment of ring 3 cannot be written | `iretq` is a fault |

For the fourth it is not one number but three, all in the page tables. While proving it I found that `Own` had said nothing of the bytes that an instruction *writes*: they, too, may depend only on what the program sees. It says so now.

**`Own` is an assumption about the processor, and a strong one**: that no instruction of ring 3 gets out, whatever it is, except by a trap. A foreign program can run far more than Kraken knows, so for foreign code it stays an assumption. It is proved only for these (`Known.lean`):
* every instruction that Kraken knows, also one with `rep` left half done: `kraken_own`;
* the division `div rbx`, as an example of one that Kraken does not know: `division_own`; `runs` shows that it does run in this machine;
* any other that somebody writes down and for which `Keeps` is proved: `keeps_own`.

**Not** covered: `popfq`, `pushfq`, `mov` to a segment, far jumps and `iretq` in ring 3, `int`, `syscall`, `in` and `out`, x87, `cpuid`, `rdtsc`, everything privileged, and all that Intel or AMD will add. For some of them the runs in QEMU are a test. In that model an instruction that faults changes nothing; the fault itself is `Step.other`.

**nano's tables** (`Tool.lean`): `tool_good`: what `boxtables` and `boxgates` make is `Good`, for all places that they accept, **if our code then sets the marks**: 0x60 in each entry of the page tables that is not 0, bit 40 in the lines 1 to 4 of the segments. `tool_bare`: without that it is not, for no places. A finding: neither program sets one of the marks. nano is not changed; a short loop in our code before `mov cr3` is enough. (The sandbox of today does it the other way: it sets the marks back to 0 after each run, see `SANDBOX.md`.)

**A second gap, found by me:** `Good` did not say that the 256 pieces of our code lie in our memory. In a page that ring 3 can write they would be the program's code in ring 0. Now it does, and statement 1 says that they do not change.

### Our code on Kraken
Kraken's memory is flat; here every address goes through the page tables. How the two are joined:

| | says |
|---|---|
| `instr_both` (`Around.lean`) | an instruction of Kraken that goes on with a small memory does the same with a larger one, and leaves the rest alone. For every instruction that Kraken knows |
| `flat_step`, `flat_steps` (`Flat.lean`) | if each address of a window leads to itself, and no other address into it: what Kraken does in this window our machine does in ring 0, and nothing outside of it changes |
| `up_way` (`Trip.lean`) | a trap out of ring 3 (`Level.lean`), then our bytes (`way.S`): the program lies on our stack with all its registers, and no other byte has changed |
| `down_way` | a program lies there: our bytes, then `iretq`: it runs in ring 3 with these registers; ds es fs gs have our data segment, so nothing of the last program is in them; no byte has changed |
| `round_trip` | both in one: a program that is trapped goes on as if nothing had been, if the code in between leaves its 176 bytes alone |
| `stop_inside`, `stop_outside` (`Stop.lean`) | see "An NMI stops the machine" |
| `marks_flat`, `marks_tables` (`Marks86.lean`) | the loop sets the marks, all of them, and nothing else; after it nano's tables are as `tool_good` asks |
| `tool_ident`, `tool_ready` (`Ready.lean`) | nano's tables meet what `up_way` and `down_way` ask for |
| `start_way` (`Launch.lean`) | from our first instruction (`cli`) to the first program in ring 3, all of `once`, `load`, `iretq`. Then `Good` and `Ready` hold, and `up_way` can go on |
| `ride` (`Ride.lean`) | a whole way into ring 3 and back in one run: our code, any number of the program's own instructions, a trap, our code. No byte differs but what the program may write, the marks in its page tables and our segments, and 176 bytes of our stack |
| `boxed_ride` (`Joined.lean`) | so record 9 of `sys` changes only its process. Assumed: `Own`; that the five numbers have 64 bits; that around.S hands over and takes back as `Rides` says |
| `rides_there` (`There.lean`) | for every memory that `sys` has ready, and every program, there is such a way; the program begins with the registers of its context, and they are there again afterwards |
| `Believed`, `Promises` (`One.lean`) | **the sandbox in one statement** (in plain words: ONE.md). Three of the five promises are proved; `starts` and `serves` not yet |
| `files_ok` (`Assumed.lean`), `real_assumed.sh` | what is assumed of around.S, computed on the memory of the running image; if all lines say yes, the assumption holds there |
| `believed_met`, `process_writes` (`Busy.lean`) | a machine that meets all of `Believed`, and whose process does something |
| `begins`, `round_there` (`Begin.lean`) | there is a machine, with nano's tables and page tables of a firmware, for which all this holds; so none of these theorems is empty |

**To be believed:**
* `Level.lean`: `iretq`, the trap, one rule for each instruction of the start; `step0`: what ring 0 may do.
* nano's decoder, the few forms that `decode` adds to it (`push`, `pop`, one form of address), and `special`, the bytes of what Kraken does not know. `trip.py` runs the same bytes in QEMU; `way.py` compares them with what the assembler makes of `way.S`. Kraken has no TF, NT, AC, ID: these flags stay as they are.
* **`Firmware`, all that is assumed of the machine when our code gets control**: 64-bit mode in ring 0; the firmware's page tables lead our addresses to themselves, writable and to be run, no other address leads there, and they do not lie where we write; four levels, no PCIDE, SMEP, SMAP or CET; NT is 0; bit 13 of dr7 is 0. Nothing in our code looks whether it is so. Not so: with five levels `mov cr4` is a fault; for the others nothing is said.
* That the processor knows "not executable" (each one with 64 bits that Intel or AMD has sold for long does; `cpuid` would say it).
* What lies in memory at the start (`Laid`): our bytes, nano's tables, two pointers, the first program. Who puts it there is not in it.

**Not in it yet:** the code between up and down, which looks at the trap; `mov cr3` for a second program.

In the end this replaces `Crossed`, the assumption about the whole of `ring.S`, by: `Level.lean` is right about `iretq` and the trap; one line each for the ten instructions; `Own`.

## 4. What stays outside
* **Processor flaws**: Meltdown, L1TF, MDS, Spectre, Zenbleed, Reptar, Downfall, `iretq` to a bad stack (espfix; no 16-bit segment here). Rowhammer.
* **Time**: how long something takes, and what caches keep. `cpuid`, `rdrand`, `rdseed`, `rdpid` work in ring 3 and tell it something of the machine.
* **The firmware**: SMM runs beside everything and sees all memory. What it has left in registers that we do not set: MTRR, PAT, other MSRs, debug and trace units; the last could even write into our memory.
* **Other processors**: they must be asleep; nothing here speaks of them.
* **Devices that write into memory by themselves**: a disk controller told a wrong address writes anywhere. Without an IOMMU our driver must be proved.
* **The TLB**: `Level.lean` looks at the tables in memory each time. True only if every change of tables is followed by `mov cr3`.
* **Virtual machines**: AMD's SEV and Intel's TDX change some of these rules.
* Whether the manual is right about the processor.

## 5. Work left
My own time, from what such steps have taken here; the time that the owner needs to check by hand is not in it.

| step | time |
|---|---|
| look up each place in the manual (needs access) | about 1 hour |
| the code between up and down: it looks at the trap | a plan first |
| the sandbox without the firmware: our own keyboard, screen, disk, timer | not estimated; without it this set cannot be used |

If the firmware has to stay for now, the set grows by `sgdt`, `sidt`, `str`, and reading cr0, cr3, cr4, cs, ss; the rules and the theorems stay the same.
