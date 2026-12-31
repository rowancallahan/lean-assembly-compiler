<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The code between up and down: a plan
Nothing of this is built. It replaces `ring.S` and the firmware; `sys` and `base.lean` stay as they are.

## A finding first: with today's switches `sys` cannot run
nano's compiled programs divide with the help of `vmovq`, an AVX instruction: 336 times in `sys`, 144 in `fat`, 112 in `boxtables`, 320 in `boxgates`. Our cr0 and cr4 make each one a fault, in ring 0 too (tried in QEMU). So the set must grow:
* **Smallest way, proposed:** cr4 = 0x40024, `xsetbv` once (**one new kind**), cr0 without EM. For ring 3 we switch cr0.TS on, so that each x87, SSE and AVX instruction is fault 7 there (tried), and off on the way up. Nothing need be saved. Before the way down seven registers get 0, against CVE-2018-3665.
* **But then nano's own tools with a division stop in ring 3**: `wc grep sort sha256sum` and the one that changes files (384 times). For them AVX must be on there: `xsave xrstor fninit`, three more kinds.

## What it does
**Up**, behind `save`: 1. Was it ring 3 (saved cs)? If not, it is a mistake of ours: `hlt`, for good. 2. Is rip an address (bits 47 to 63 are 0)? If not, the number becomes 13: `iretq` to it would be a fault in ring 0. On some processors an interrupt can come between a bad jump and its fault. 3. cr0, then cr3: the tables of the system. 4. The 22 numbers go into the context of the process, where `sys` looks for them; the clock, too. 5. Back into the loop of `base.lean`. **Down** (record 9): the same backwards; flags `and 0x254DD5, or 0x202`; cs and ss are constants. About 120 instructions; new to Kraken are only `mov` to cr0 and cr3, which have rules.

**It decides nothing. `left` in `sys.lean` does, as today:**

| number | what `sys` does |
|---|---|
| 128 | a request: looks at the rights, answers in rax |
| 0 to 31 but 2, 8, 15, 18 | the program is stopped, with the reason |
| 15 | nothing: some interrupt controllers report it without a cause |
| 32 and more: the timer | tells the driver (record 10), looks for a key; after 10 seconds, or at Ctrl-C, stops the program |
| 2, 8, 18 | never get here: the machine has stopped |

## What becomes of the duties of `ring.S`

| stays, now proved | falls away |
|---|---|
| registers, frame, flags, segments, context | putting back the firmware's cr0, cr4, cr3, gates, segments; `sgdt sidt str`; the second `iretq` |
| gates, task state, switches: once (`once`) | `cpuid rdmsr`; cr2 (`sys` does not look at it) |
| the clock: a count of timer interrupts, 100 a second | `rdtsc lfence` |
| `int n` for the firmware becomes a call of the timer driver | `verw`, if the owner agrees: see README, "Processor flaws" |

**Two sets of tables**, as decided (BOSS alone in those of a process). The system's own: the window at 2 GiB, which nano's theorem wants there, and one to one BOSS, the screen, the registers of the devices. So `Ident` ("each address leads to itself") is too narrow for `base.lean`: it must become "address a leads to place f a, and no other address there".

## The theorem
`kraken_never`, `kraken_typed`, `kraken_blind` (`code/Sand86.lean`) already speak of a whole life: any number of commands, requests, interrupts, any program. They rest on assumptions; two kinds of them are to be replaced:
* `Enter`, `Crossed`, `Passes` (what `ring.S` does) **become theorems**, from `round_trip`, `Own` and the code above.
* `Reply`, `Gives` (what the firmware does) become the promises of our drivers.

Then: *from `start_way` on, whatever the program is, whatever keys and interrupts come, after any number of steps: each block is as it was, or the typed rights allow to write it; two machines that differ only in blocks that they do not allow to read (and partition 1) are the same to the program; and only the program's four areas and its context have changed while it ran.*

`base.lean` calls 9 functions of the firmware while it runs: HandleProtocol, ReadBlocks, WriteBlocks, FlushBlocks, CopyMem, WaitForEvent, ReadKeyStroke, SetAttribute, OutputString; about 8 more at the start. **Our drivers stand at the same gate, under these names, with the same arguments.** So no byte of `sys` and `base.lean` changes, nor a proof about them.

## What each driver promises

| name | promise |
|---|---|
| `Disk` | a read or write concerns the one block named and the 512 bytes named; the device touches no other memory, ever; "0" means done; a flush brings all to the medium |
| `Keys` | changes nothing but the place for the key |
| `Screen` | changes nothing but the picture |
| `Timer` | comes again and again, with its number and no other; tells the controller; changes only its count |
| `Still` | no other device interrupts or writes into memory; the other processors sleep |

## The first machine in QEMU: four drivers

| | how | new instructions | size (guess) |
|---|---|---|---|
| disk | NVMe: also in many real computers; virtio would be as large, and for QEMU only. Commands in memory, two registers, asked in a loop | none | 250 instructions |
| keys | PS/2, asked in a loop; then nano's proved `keys`. Many laptops have it inside | `in`; `out` if it must be set up | 40 |
| screen | the picture memory, which the firmware names before it goes; our proved `pixels` | none | 80 |
| timer | the processor's own (local APIC) | none | 20 |
| leaving the firmware | ExitBootServices, tables of the system | none | 100 |

**Port nothing.** As I remember them, Linux's drivers for NVMe have some 8000 lines, for PS/2 some 3000, since they serve every device; seL4 has none for disks. I would write ours from the public specifications and read Linux for the faults of real devices, with credit. nano's `drivers.c` (Apache) shows the size: about 40 lines for NVMe, reading only.
**Not in it: USB.** Without it no stick and no USB keyboard once the firmware has gone. That driver (xHCI) is larger than all the others together.

## At the start
* **An NMI during `once`:** `lgdt` and `lidt` come directly after `cli`. Then only these two instructions are open: there it is the firmware's matter or a reset; no program has run yet and nothing was written. After them it stops the machine; rsp is ours already.
* **Who checks `Firmware`?** Mostly the processor, without a new instruction, if `mov cr4` comes next. Five levels of tables: `mov cr4` is fault 13. NT: `iretq` is fault 13. Bit 13 of dr7: `mov dr7` is trap 1. All three come to step 1 of "Up", ring 0, and stop. PCIDE, SMEP, SMAP, CET: off from then on. 64-bit mode: else our first instruction would not be one. This needs 216 more bytes of stack, and `once` in a new order.
* **Left to believe:** that the firmware's tables lead our addresses to themselves (UEFI says so). Checking it costs `mov` from cr3 and some 40 ordinary instructions. I would leave it.

## Order and my own time
1 AVX in the set, `once` in the new order: 1 hour. 2 `Ident` made wider: 1 to 2 hours. 3 the code, and its proof: 2 to 4. 4 the join with `code/Sand86.lean`: 2 to 4, the least certain. 5 the drivers, running and tested in QEMU: 4 to 8. Proofs of the drivers need a description of each device; no estimate.

**For the owner:** AVX for programs, or not? NVMe and PS/2 first, and USB when? May `in` and `out` come into the set?
