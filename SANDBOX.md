<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The sandbox: any machine code from the disk, with rights that are given to it
Separate from the trusted screen, where a file never runs: nothing of that one is changed or weakened. Rules: `spec/Sandbox.lean`; code: `sandbox/`.

## On one page
**What is promised.** You type which blocks of the disk a program may read and which it may write, and start it. The program may be any machine code, also a hostile one. Then:
1. every block that it may not write is as it was;
2. it learns nothing about blocks that it may not read, but for its own file, and the first block and length of the spaces that it was given;
3. when the prompt is back, nothing of it is left in the memory of the system and of the programs. The firmware may keep copies of blocks, which no program can reach. What it was allowed to write on the disk stays.

And nothing that you type goes beyond the limits that stand on the disk itself.

**What is proved, in Lean.** All three points, for the part that decides (`sys.lean`), if the small part below does what it is told; for any program and any number of commands. The first one also if the power is cut in the middle, if the disk then damages no more than the physical sectors that it was told to write. And that code in ring 3 cannot get out of its own memory, on Kraken's model of the processor.

**What is assumed.** That the small part which carries out the decisions (`base.lean`, `ring.S`) does what it is told; that nano's compiler translates `sys.lean` rightly; that the firmware, its drivers, the disk and the processor do what their manuals say. If one of these is wrong, the proof says nothing.

**What is only tested, in QEMU.** Those assumptions: before each step the disks and all memory of `sys` and of the programs are compared with what the proof expects, and the gates out of ring 3, but not the memory of the small part itself or of the firmware. Programs that try to get out; random requests; disks that report errors; and mistakes planted by us, which the tests must notice.

**What is not promised.** Nothing about time: a program may guess something from how long things take. Nothing about a real computer: it has never run on one. An alarm of the hardware (NMI, machine check) stops or resets the machine; while the firmware works, its own handler decides.

## What has to be believed
The whole list, for the three promises above. "Tested" means: in QEMU, an imitation of a computer, never on a real one; and a test shows that something goes well, not that it always does.

| | what is believed | if it is wrong | what tests it |
|---|---|---|---|
| 1 | **The processor** does what Intel's and AMD's manuals say: a program in ring 3 reaches only the memory that its page tables show, and can get out only through our gates. | A program can read and write everything. | Programs that try to get out, one for each way that we know; all 256 interrupts by hand. Not tested: mistakes of real processors (see below). |
| 2 | **`ring.S`**, the piece of assembly that goes into ring 3 and back, about 200 instructions, loads and saves the registers of a program rightly and touches nothing else. No model of a processor that we have knows its instructions, so it cannot be proved now. | A program gets wrong values, or gets out. | The program `keep`: a value of its own in nearly every register, many interrupts, then all is compared. Five mistakes planted in `ring.S` are noticed. |
| 3 | **`entry.S`**, the first instructions and the way to the firmware and back, 26 instructions. It belongs to the trusted screen. | Anything. | `test/gate.py` there; and each test here goes through it. |
| 4 | **The firmware** reads and writes the block that it is told, and no other; it writes only into the memory that it is given; its handlers of interrupts leave our memory alone. | A wrong block is written; or the table of rights changes. | `obey.py`: before each step the memory of `sys` and of the programs and all blocks of two disks are compared with what must be there; not the base's own memory, nor the firmware's. Only for the firmware that comes with QEMU. |
| 5 | **The disk** tells the truth: if it says "written", the bytes are there; if it says "flushed", they stay without power; and if the power is cut it damages only the sectors that it was writing. | After a power cut a block may be damaged that was not to be touched, or something is lost. | Seven power cuts, by killing QEMU; what an imitated disk gets for a flush, for five kinds of disk. Nothing about a real disk. |
| 6 | **The very beginning**: entry.S and `PREP` take the memory, put our code there and start it with the right five numbers; and the firmware's answers at the start are true: how many disks there are, where its functions stand. What the base makes of it is proved. | The machine would not start, or use a wrong disk. | Each test starts so; disks without our mark, two with it, broken tables. |
| 7 | **nano's compiler** makes of our Lean programs machine code that does the same, and that writes only where it may. nano has a proof of this; it is not joined to this system yet. | A decision about a right could be wrong. | `obey.py`: 889 runs of the programs compared with Lean's own answer, all the same. |
| 8 | **Our own short description of the processor**, 20 kinds of instruction, on which the base's machine code is proved, fits the real one. To be shown with Kraken's, which others have written and tested. | The proofs about the base would be about another machine. | All tests of the base. |
| 9 | **For "it learns nothing":** the base does the same, whatever lies in a block that the program may not read. Proved for ring 3, not yet for the base. | A program could find something out. | `twin.py`: the same run twice, with other bytes in the forbidden blocks: 2700 steps, the same memory. |
| 10 | **Lean** itself checks proofs rightly, with its three usual axioms. | A proof could be none. | Nothing of ours. |

**Not looked at:** devices that write into memory by themselves, a hidden interrupt of the mainboard (SMI), bits that tip over because a program hammers on the memory next to them, and everything that can be learned from time.

The rest of this file is for those who want to check it.

![a program, refusals, a stop by Ctrl-C](sandbox/screen.png)

You type `r:2 w:3 NAME WORDS`: NAME, a file on partition 1, runs in ring 3 with 64 MiB of its own; it may read the blocks of partition 2 and write those of 3 (`r:100-199`: blocks). Without `r:` and `w:` it may only print.

## Files, and a power cut
![after a power cut: the old text is whole; a new one is written; another partition is refused](sandbox/demo.png)

`r:3 w:3 save note.txt WORDS`: a program of the branch `keep_round1_files` changes files in a FAT32 volume, here on partition 3; the system knows only blocks and the right `w:3`. `sandbox/demo.py` cuts the power (QEMU is killed) after 1, 2, 3 .. writes, starts again and reads: 7 cuts, 3 times the whole old text, 4 times the whole new one, and nothing outside of partition 3 had changed. That the text is whole is the promise of that program and of the disk, not of the sandbox (`FILES.md` there); that nothing else changes is ours.

## The target
For every list of bytes as code, every input, rights r typed at the start, any end (finished, time, a key, a mistake):
1. each block that r does not allow to write is unchanged;
2. nothing that the program learns depends on a block that r does not allow to read (its own file and its rights it knows);
3. afterwards the system is in its start state again: so the same holds for the next program, for ever.

This is `Claim` in the spec. **It is proved there for the rules (`claim`, `proofs/Confined.lean`); for the machine all three points are, with what stands under "Proved" as assumptions.** `never_beyond_the_limits`: a block outside of the limits never changes, whatever is typed and whatever runs.
The backbone is one state, `Safe`: the system waits for a command, no process is there. For the machine three things have to be shown: the start makes it; every step of any code in ring 3 keeps what is outside of its four areas (`box_safe`); every answer of the system keeps the table of rights within the limits (`step`).

## Limits: rights that nobody can go beyond
Block 1 of the disk has a table: what may be read and written at most, by anything that ever runs. It is written on another computer: `sandbox/disk.py IMAGE r:0-92159 w:83968-92159`. It is read once at the start. What is typed must lie within it. No request changes it. Whatever it says, nothing up to the end of partition 1 can be written: the system itself, this table and the partitions stand there. A table that says otherwise, or goes beyond the disk: the machine does not start.
**What may be written must be whole physical sectors.** Many disks have blocks of 512 bytes, but write 8 of them at once: they read 8, change one and write 8. If the power is cut then, all 8 may be damaged, also one that nobody may write. So each `w:`, in the table and typed, must begin and end where such a sector does; else a sentence and the number of blocks. The firmware says how large the sectors are; we take 8 blocks at least, because some firmware says less than is true (seen: 1 for an NVMe disk with sectors of 4096 bytes in QEMU). If a disk writes more than 8 blocks at once and the firmware does not say so, a power cut may damage neighbours. The rights that a program gives to a program that it starts are not checked for this: they lie within its own.
Rights are given at the start only; `grant` in `sys.lean` is the place where a change would go.

## Requests: `int 0x80`, number in rax; answer in rax: 0 yes, 1 refused, 2 the disk (only for 1, 2 and 5); all other registers stay
| rax | |
|---|---|
| 0 | finish, status rdi (its low byte) |
| 1, 2 | read, write block rdi (512 bytes, counted from the start of the disk) to, from address rsi |
| 3 | print rsi bytes, at most 4096, at rdi |
| 4 | start another process: rdi points to 304 bytes: address and length of its code, of its input, how many spaces it may read, may write (at most 8), then 8 and 8 spaces, first block and count; numbers of 8 bytes. The starter waits; then rdx is the status, 256 if it was stopped. Four deep at most |
| 5 | flush: 0: the disk was told to put all blocks written before on its medium, and said that it did. Refused without any `w:`. The system does the same at the end of each command, also of one that was stopped |

2: the disk reports an error, or the block did not get there; for 5 also: nobody can tell this disk to flush. After a read that failed the 512 bytes are zeros. The machine goes on. An error while the system itself reads (the start, a program's file) stops it, with `STOP: the disk does not answer`. On USB one error of a write is enough for that: the firmware's driver does not get to the disk again afterwards (tried).
**Flush does not rely on the firmware's function for it.** In EDK2 the drivers for SATA, USB and SCSI answer "done" there and send nothing (found by the session for files). So `base.lean` sends the order itself, through the driver below: FLUSH CACHE EXT for ATA, SYNCHRONIZE CACHE for SCSI and USB; for NVMe and virtio the firmware's function sends it. Seen in QEMU for all five, from what the emulated disk got; on a disk of another kind: 2. Whether a real disk tells the truth is not known to us. **On a disk in the old IDE mode (not AHCI) nothing is written, and 2 is the answer to 2 and 5:** the firmware's driver there looks at the error too early, and a write that failed was answered 0 (seen once on QEMU's `pc`). By its source the same can happen to a read: then the 512 bytes may be zeros, with answer 0. The system says so once, at the start from such a disk. Zeros in place of block 0 or 1 are no mark and no table: then it does not start.

At the start: code at 0x80000000 (read only), input, rsi bytes, at rdi = 0x81000000 (read only), output 16 MiB at r8 = 0x82000000, work 44 MiB at rdx = 0x88000000, rsp its end. A jump to r15 prints the first rsi bytes at r8 and finishes with status rdi: so code made by nano runs as it is. At 0x801FF100 stand its own rights: two counts, 8 spaces to read, 8 to write.
Files are a matter of the program: the system knows only blocks. The list of all requests of a program is what `play` in the spec goes through; an audit trail would be this list. Nothing prints it yet.

## Pieces
| there already | new |
|---|---|
| `start/entry.S`, the assembler in `start/base.lean` | `ring.S`: into ring 3 and back, the only new assembly |
| nano: `boxtables`, `boxgates` with their theorems, `fat`, its tools as programs | `base.lean`: does what records say, decides nothing |
| `box_safe`, `box_blind` about these tables | `sys.lean`: all decisions; `show.lean`, `words.lean`: text |

## Beside the firmware, whose drivers stay in use
* **Interrupts, timer.** In ring 3 our own gates are loaded. An interrupt of a device (32 and more, not 128) ends up in `sys`; it goes to the firmware as `int n` with the firmware's own tables, stack and gates: its handler runs as if the interrupt had come there, and tells the controller itself. We need no driver for a timer.
* **Who raised it?** Gate 128 is the only one that ring 3 may call. `int n` with another n gives fault 13 with an error code, never gate n; so what arrives at gate 32 or above came from the hardware. All 256 were tried. A program can wait for an interrupt, but it cannot choose which, nor make one. Numbers below 32 are faults of the program: it is stopped. The NMI (2), an error of the hardware (18) and a double fault (8) stop the machine: none of them is the program's. 15 without a cause is what some firmware lets its APIC report: the program goes on. If a firmware used 128 for a device, that interrupt would be taken for a request.
* **What the firmware does meanwhile:** its timer handler runs its own events (keyboard, console), in ring 0 with its own tables. Its memory is not in the tables of a process, also not read only: `info mem` of QEMU lists what ring 3 reaches, the four areas and nothing else, and for ring 0 one page of 2 MiB, BOSS.
* **Page tables.** Three sets: the firmware's; ours (entry.S: the firmware's, and our window in place of the third gigabyte); one for each process: its four areas and BOSS, which has the gates and `ring.S`, at the same address in all three. On the way out of ring 3 the firmware's tables come first, then its segments, then the empty table of gates of `entry.S`: the segments may lie above 2 GiB, where ours show the window (seen in QEMU with 2700 MB). All of our memory comes from AllocatePages, so the firmware leaves it alone.
* **Time.** The processor's clock at each trap: 10 seconds for a command. Ctrl-C is looked for at each interrupt in ring 3, and at a request if the last look is 50 ms ago: a program that prints without a pause is nearly always in the firmware, and no interrupt comes in ring 3 then. Both need the firmware's timer interrupt to go on.
* **Switches.** Changed for good: no syscall, no sysenter, pages can be not executable, no global pages, XSAVE on, for x87, SSE and AVX only (`prep`). Only for ring 3: cr0, cr4 (no clock, SMEP, SMAP, UMIP), segments, gates. Not put back: the task state and local table (ours stay loaded, the firmware had none), debug registers (off), the bases of fs and gs (0). If the firmware uses a task state, PCID, shadow stacks (CET) or five levels of tables, the machine stops at the start; if it changes cr4 later, it stops before the next way into ring 3. Which registers XSAVE keeps is set again each time.
* **What a program leaves behind:** flags, x87, SSE, AVX, MXCSR and segments are set anew before the system goes on; the next program gets zeros and the state after a reset (`mark`, `x87`, then `clean` in the tests), and zeros in all of its memory.
* **Which disk.** Only one whose first block begins with `SANDBOX DISK` (an old partition table, MBR, in the same block); two of them, or none: STOP. So no other disk is ever written.

## The state at the doors of `ring.S`
It lies at BOSS, zero but for it and the gates. Read by somebody else at faa0f884; the repairs after that are not.
* **`begin`, `enter`, in:** ring 0, interrupts off, our tables (window, BOSS, the firmware's memory), the firmware's cr0, cr4 (without global pages, with XSAVE) and segments, an empty table of gates; r15 where to go on. `enter`: rcx a context in the window, rdx real address of tables that show BOSS for ring 0 at the same address.
* **Into ring 3:** interrupts on, IOPL 0, cs 0x23, ss 0x1B, all registers from the context, tables of the process, our gates, task state, cr0 and cr4.
* **Out of ring 3, by any gate:** interrupts off, the processor's frame at the end of our stack in BOSS, tables of the process.
* **out, to r15:** as at `enter`, the context is complete in the window, x87 and SSE as after a reset, direction flag 0; all registers and rsp are lost.

## Known mistakes of processors and systems
| | |
|---|---|
| `mov ss` holds back a debug exception (CVE-2018-8897) | debug registers off in ring 3; `mvss` tried |
| fault at `iretq` itself (CVE-2014-9322), espfix | code and stack segment are our constants, the address is one that the hardware saved in ring 3; no 16-bit segment, no local table. Forged frames, far jumps, calls and returns are tried: all stopped, or harmless |
| FPU state (CVE-2018-3665); AMD leaves the place of the last x87 instruction | saved and loaded at once at each switch; `fninit` before |
| Meltdown, L1TF, MDS | BOSS is made zero at the start and holds only the registers of the process that runs, no block of the disk; `verw` before ring 3. The rest is assumed |
| Zenbleed (CVE-2023-20593), Reptar (CVE-2023-23583), Spectre | assumed: repaired by microcode, or not used |
| NMI, machine check | in ring 3 both stop the machine, with `STOP`. While the base runs, under our page tables, there is no gate at all (`entry.S` loads an empty table): both are a certain reset, and never a jump through our data. While the firmware works, its own handler has them. Nothing is written by them, and a write that was cut off is covered by `never_cut` |

## Time (a plan; nothing of it is a theorem, only the clock is built)
"Not read" is about what the processor gives to the program, not about how long things take or what is in its caches. No part of the safety rests on a secret (no token, no hidden address): what leaks through time can reveal data, but never raise a right.
* A refusal looks only at the number of the block and the table, never at the block. Keep it so.
* Clocks that are left: a loop that counts, the time of its own requests, the interrupts.
* To come: between two programs clear caches, branch predictor and buffers as far as the processor offers it; a slot of fixed length for a program that runs over something secret. See Ge, Yarom, Chothia, Heiser, "Time Protection" (EuroSys 2019). Only one core runs.

## Proved
About the Lean source of `sys.lean` (`./check.sh`):
* `never` (`proofs/Onward.lean`), the owner's first point for the system: from the start on, after any number of rounds, whatever the programs, keys and processes do: block `c` of disk `e` is as it was, or all three hold: the disk is one of ours (`SANDBOX DISK` in block 0), the table in its own block 1 allows to write `c`, and `c` lies behind partition 1.
* `never_cut`, `limits_hold` (`proofs/Cut.lean`): the same if the power is cut at any moment, and over any number of starts. What is assumed about the disk is `Dark`: each block is as it was, or it lies in the physical sector of a block for which there was an order to write since the start. Blocks 0 and 1 never change, so no restart gives more than the disk gave at first.
* `typed_writes` (`proofs/Typed.lean`), the first point for what was typed: from the moment at which the typed rights are given up to the next prompt, or to a power cut before it, a block has changed only if it is one of our disk and the typed rights allow to write it. After a power cut a sector that an earlier command wrote and that never came to rest may be damaged, too; the next theorem takes this away.
* `typed_only`, `nothing_open` (`proofs/Settled.lean`): **each command ends with a flush by the system itself.** So at every prompt no order to write is still under way, and what is typed next is the only thing that a power cut can touch; or the disk did not answer 0 to such a flush, once since the start: then the user has read `the disk did not say that all is written`. Assumed: a flush that is answered with 0 has brought all earlier orders to the medium (`Track`).
* `doors` (`proofs/Doors.lean`): from the state that `sys` has made, ring 3 has one gate that it may call, 128, no far jump out, and no port.
* **The assumption is one definition, `Obey` (`proofs/Rounds.lean`)**: what one record does to the memory and the disks. It is about `base.lean`, `ring.S`, the firmware, nano's compiler, and the processor. And `Start`: the cells and tables are zero at the start.
* `only_with_a_right`, `reads`, `writes`, `starts`, `grants` (`proofs/Guarded.lean`): an order to write has a right for it; a request is answered as `serve` does, if the addresses are good; what is typed must lie within the limits.

* `blind` (`proofs/Blind.lean`), the second point: two machines with the same memory, whose disks differ only in blocks that the command may not read, have the same memory after every round, up to the prompt: so every byte that a program gets, and every letter on the screen, is the same. `typed_rights`, `loading`, `run_begins`: the rights in it are the ones that were typed. **Its assumption is `Twin`**: a record does the same in both machines, if it finds the same memory and the same block; keys, clock, interrupts and the choices of the processor are the same in both. Nothing is said about time.

* `prompt_blank` (`proofs/Swept.lean`), the third point: at each prompt all of the memory of `sys` and of the four processes is 0, but for the places in `Stays`: what the start has found out, the limits, the page tables, the last key, and the text of the prompt. The disk is not in it: what a program was allowed to write stays; so do the letters on the screen. `End` (`proofs/Alone.lean`) joins it to a command: after each round the command goes on, or the prompt is back and nothing is left. It is made true by `clean` in `sys.lean`, which writes the zeros; that costs about 0.13 s at each prompt in QEMU.

About ring 3, on Kraken's x86-64 (`code/ring3.sh`, `code/Ring3.lean`): `obeys`: whatever code runs as a process, record 9 keeps to `Obey`: all outside of its own 64 MiB and its context stays as it was (nano's `box_safe`). `twins`: it keeps to `Twin`, also if the firmware's memory differs (nano's `box_blind`). That the page tables are at their place, and that `boxtables` said yes to them, is proved, not assumed (`Right`).

An interrupt does not disturb a process (`code/Crossing.lean`): `held_start`, `held_still`, `held_on`: if `sys` leaves the registers and the memory of a process alone between two records 9, the process goes on as if it had not been stopped: registers, flags, next instruction and memory are those of one run of Kraken from the start, over any number of interrupts. 

**Assumed: `Crossed`** (`code/Crossing.lean`), one sentence about ring.S and the processor: ring.S puts the registers of the context into the processor and those of the processor back, and between the process makes whole steps of Kraken.
- Why it is not proved: Kraken has no words for `iretq`, `xsave`, `xrstor`, the control registers, `lgdt`, `lidt`, `ltr`, `lldt`, segment registers, `popfq`, `fninit`, `verw`, `rdtsc`, nor for the trap. Those are the greater part of ring.S; a model of them, written for this proof, would itself be an assumption.
- What tests it: the program `keep` (`sandbox/programs.S`, in `sandbox/test.py`): all registers but the counter, the wide registers and the flags have values of their own, through interrupts in a loop, then in the middle of `rep movsb`; at the end all is compared. In a longer run than the one in the tests, counted in QEMU's log: 41 interrupts of the clock in the loop, 657 in the middle of `rep movsb`, 100 in the rest, all well. Three mistakes planted in ring.S are noticed. Only in QEMU, without KVM.
- If the number is 128, the process stands at the two bytes `CD 80`. So `Crossed` is false for an `int 0x80` with a prefix, and if a device had the number 128 for its interrupt: `sys` would take that for a request of the process, and look at its rights as for any other; which numbers the firmware gives to devices is not looked at.
- `Crossed` is false if an interrupt comes in the middle of a `rep movsb` or another `rep`: for Kraken that is one step, the processor stops half way and goes on later. So nothing is proved of a process with `rep` that is interrupted there; in the test all goes well.
- What Kraken does not know and an interrupt does change: the segment registers ds, es, fs, gs. A process that loads 0 into one finds the data segment there after an interrupt.

The base calls ring.S rightly: `does_ring` (`proofs/Rings.lean`), `does_ring9` (`code/Crossing.lean`): at record 9 for process j, with its page tables there (`Right`), the base's machine code gives ring.S the place of the context, the real place of the page tables and the way back, or the machine stops. After it, the memory of `sys` is exactly what `Crossed` says, no disk has changed, and `Obey` holds. The marks that the processor makes in the page tables (used, written) are gone again: nano's tables have none (`tables_clean`), so taking the two bits out of each entry gives back the same tables. Assumed for that, `Back` in `proofs/Disks.lean`: ring.S changes nothing of the base's own memory in the window, and in the page tables only those two bits.

About the machine code of `base.lean`, on the short processor of `proofs/Machine.lean`: `does_these` (`proofs/Called.lean`): the records 1, 2, 3 and 11 (copy, write a number, run a program of nano, zeros), and how a record is read and its code found, do what `Obey` says, or the base stops; they write nowhere else, and no code is written. For record 3 it is assumed (`Ran`) that a program which ends well gives what its Lean text says, and that it writes nowhere else but in its place for output and its own place to work: the claim of nano's compiler. That the output of `sys` fits into its 2 MiB is proved from its text: at most 540000 bytes for any input (`m_short`, `proofs/Short.lean`); behind that place lie the numbers of the base on which all rights hang. That the output of the other programs fits into their 16 MiB is assumed; with today's nano no output has more than 2 MiB (its theorem `NanoMain.out_le`). **The build is for nano's commit cdec48c6 only,** and `build.sh` stops with any other. For zeros the length must be a multiple of 8: the base writes 8 at a time. `sys` gives no other lengths (`Fit`, proved). That Kraken's processor does the same with the bytes as the short one is not yet shown for this base.

`does_disk` (`proofs/Disks.lean`): the records 4, 15 and 6 (a block from the disk, the same for a process, a block to the disk) do what `Obey` says, or the machine stops: the disk and the block that the record names, no other, and the answer in its cell. Of record 6 it says one thing more than `Obey`: if the cell says 0, the block on the disk is the 512 bytes that `sys` gave; and after an error it is still a block of 512 bytes, but nobody knows which. Assumed there, not proved:
- `Reply`: what the firmware's ReadBlocks, WriteBlocks, HandleProtocol and CopyMem do when they are called so, through the gate of `start/entry.S`: they change nothing of our memory but the place they are given; a read changes no disk; a write changes no block but the one named, whatever it answers; if the answer is 0, the bytes are right. A disk that says 0 and has not written is outside of this.
- For the next three also: WaitForEvent, ReadKeyStroke, OutputString and SetAttribute change nothing of our memory but the place they are given.
- `Home`, that the firmware's numbers (gate, disks, functions) stand where they belong, is no assumption any more: see `began`.
- A power cut in the middle of a write is not in `Reply`; that is the matter of `proofs/Cut.lean`.

`does_keys` (`proofs/Pressed.lean`): the records 5, 12, 8 and 10 (wait for a key, look for one, print a text, an interrupt for the firmware) do what `Obey` says, or the machine stops. `Obey` does not say which key comes, nor what stands on the screen, and so neither do they. Assumed for 10: the firmware's handler leaves our memory and the disks alone.

`does_flush` (`proofs/Flushes.lean`): record 14 does what `Obey` says, or the machine stops: whatever the firmware answers in its twenty calls, the code comes to an end, no block changes, only cell 3 of `sys` changes. The command byte that goes past the driver to the disk is 0xE7 or 0xEA (ATA) or 0x35 (SCSI, USB), so always one to flush. Assumed: each call writes only the pieces that `Sites` (`proofs/Disks.lean`) names, and none changes a block. Not proved: that the other arguments and the rest of the command are right (only tested), that no error goes unseen, and that the bytes are on the medium when the disk says 0.

`does_boss`, `does_wipe` (`proofs/Wiped.lean`): record 13 (segments and gates go to BOSS) and record 16 do what `Obey` says, or the machine stops. Record 13 is proved for bytes 0x8000 to 0x9FFF of BOSS; `sys` names no others (`r13_a`, `proofs/Kept.lean`), the base itself would allow more. Of record 16, the wipe at each prompt, more is proved than `Obey` says: what a command has left in the base's own memory is 0 (`Gone16`): the arguments of the last record, the key, the place for the firmware's answers, the block, the memory of nano's programs, and all behind the last record. Assumed: CopyMem to BOSS; and that BOSS lies below 2 GiB, so what is written there changes nothing in the window (`far`). That the old registers and the stack in BOSS become 0 is not said by a theorem: BOSS is not in the model but for the gates; the test `left` reads it.

So each of the 15 kinds of record is proved for the base's machine code, from the head of its loop to the head of its loop, with the assumptions named here.

The first part of the base, from its first instruction to the head of the loop: `began` (`proofs/Home.lean`, `proofs/Began.lean`): the machine stops, or it comes to the head of the loop and all is `Ready`: the firmware's numbers in their place, for each of at most 600 disks the four that belong to it; the first record; and what `sys` finds is 0, but for what the base says about the disks. `ready_start`: that is `Start`, the state from which on `never` and the other theorems about `sys` speak. Assumed: `Gives` (`proofs/Began.lean`), what twelve kinds of calls of the firmware do at the start, among them AllocatePages for BOSS, LocateHandleBuffer and HandleProtocol for the disks; that the firmware's own tables, where the base reads them, stay as they are; that `begin` and `note` of ring.S leave the window alone; and that the base is started as `began` says: the five numbers in their registers, the image in its place. The last is the work of entry.S and `PREP`, tested only. What the base tells `sys` about a disk (its size, its sectors) is not in the theorem: only where it stands.

**All of it together: `machine_never`** (`proofs/March.lean`), `machine_always` (`code/Always.lean`): the base's machine code, from its first instruction on, stops before its loop, or comes to the loop; and then after each record, for any number of records, whatever keys, programs and processes do, each block of each disk is as it was at the start, or the disk itself allows to write it: its first block has our mark, its table of limits allows the block, and the block lies behind partition 1. If the machine stops in a record, no disk has changed in that record. `step`: one record, of whatever kind, is one step more in a round of `sys`, so all that is proved of `Rounds` and `Part` holds for this machine. `orders` (`proofs/Neat.lean`): what the base must be able to rely on, `sys` keeps: the page tables are there at each record 9; the length of 11 is a multiple of 8; 13 stays in the window of BOSS; and `sys` runs again only with the last record of an output. Assumed: all that this section calls assumed, and nothing more. The theorem looks at the disks between two records, not in the middle of an order to write: for that there is `never_cut`, with `Dark`. It is about the short processor of `proofs/Machine.lean`, not yet about Kraken's.

**And with the rights that were typed: `machine_typed`** (`proofs/March.lean`), `machine_typed9` (`code/Always.lean`): from the moment at which the typed rights are given (state 17 of `sys`) up to the next prompt, or to a stop, after each record: a block has changed since then only if these rights allow to write it, on a disk with our mark; and in a round in which no process asks (every state but 8 and 12) nothing changes at all. It is `typed_writes`, carried to the machine code by `step`. The typed rights are here the table that `sys` has made of the letters (`Sys.typed`); what the letters mean: the next paragraph. For a power cut there is `typed_only`, of rounds: the first round after which it can be used is any `Head` of the machine.

**What the letters mean** is written in `spec/Typing.lean`, about 80 lines: `8-20` are the blocks 8 to 20, both with them; one digit, 1 to 4, is a partition; a number has 1 to 12 digits; refused are `20-8`, a missing number, a number behind the end of the disk, a partition without blocks or beyond the disk, another letter than `r` and `w`, a ninth right of a kind. The same right twice is no mistake. Two things that one may not expect: the kind of a partition is not looked at, so one that was deleted, but whose numbers still stand in the table, is taken; and `r:03` is refused, `r:3-3` is block 3. `line_means` (`proofs/Letters.lean`): in the round in which `sys` reads the words of the line (state 6), it says the sentence about rights, or the one about names, exactly if the spec says so; else the next round is the one of `machine_typed` (state 17), and the rights are exactly those of the spec. Assumed there: the words lie in the input as `words` gives them, the partition table behind them, and the disk has fewer than 2^64 blocks. Not proved yet: that `words` cuts the line at the spaces, and that the two lie there. `sandbox/letters.py` reads lines, two thirds of them hostile, in three ways: in Python, by the spec, and by `words` and `rights`; 20000 lines, no difference.

**Planted mistakes that a proof must notice:** `sandbox/proof_faults.py`: 32 of them, in the machine code of the base and in `sys.lean`; for the base also in the proof's own text of that piece of code, so that not only the line `this is the code` breaks. One stop of the base was found to be needed by no theorem: that of record 9 for places outside of the memory of `sys`. `sys` never gives such a record (`orders`); the stop stays, as a second lock.

**If the firmware says a wrong size or a wrong physical sector.** `machine_never` uses neither: what may be written hangs only on blocks 0 and 1 of the disk itself. So:
- Size too large: the limits and a right may name blocks that the disk does not have. An order for one goes to the firmware, which must refuse it (row 4 of the page); no other block is allowed by it. Size too small: the machine stops at the start, or refuses rights that would be good.
- Sector too large, or a wrong first sector: rights are refused that would be good, or allowed at borders that are none; the second is as bad as the next line.
- Sector too small (we take at least 8 blocks): as long as the power stays on, nothing. If it is cut during a write, the disk may damage the whole real sector, so also blocks beside the right, and beside the limits, up to the size of the real sector; just behind partition 1 that can be the end of partition 1. `never_cut`, `limits_hold` and `typed_only` stand on this number. Against that: leave a gap in the limits, as large as the largest sector one expects.

**Not proved:** `Twin` for all but ring 3; that Kraken's processor does the same with the base's bytes. Of the third point, for what `ring.S` keeps for itself: only tested. The firmware's drivers may keep a copy of a block in their own memory; that memory is not in the page tables of any process.

**Kraken knows nothing of the bits "accessed" and "dirty"**: a processor writes them into the page tables while a process runs, so there the tables change, and `Obey` would be false for record 9. `base.lean` therefore makes them 0 again after each run. That these bits do not change where an address leads is assumed (Intel SDM 3A, 4.8). Found by reading the RAM of the machine (`left` in `test.py`), not by a proof.

**`Obey` is tested as it is written** (`sandbox/obey.py`): QEMU stops before each record, and all 288 MiB and all blocks of two disks are compared with what the record may change. The gates, segments and task state in BOSS are compared, too, but for three marks that a processor writes there (`busy`, `accessed`). Every third read for a program is made to fail. Lean runs nano's programs once more on the same inputs, and must give the same outputs. A disk in `Obey` is a whole disk: the firmware offers each partition as one more, which `sys` leaves alone. **`Twin`** (`sandbox/twin.py`): one run is recorded and played twice, with the same clock, keys and interrupts, once with other bytes in the blocks that the command may not read. Before each record the memory of `sys` and of the processes must be the same in both.

## Trusted, not proved
`ring.S`, `entry.S`, the firmware and its drivers, `PREP`, that the processor walks page tables and uses gates as nano's `walk` and `call` say, and nano's compiler as in `ASSUMPTIONS.md`. Assumed of the firmware: it leaves our page tables, BOSS and the switches of the processor alone, but for cr4 and XCR0, which are looked at. Not looked at: devices that write to memory by themselves; an SMI in the switch; Rowhammer from a process's memory against the page tables; the branch predictor against `sys`. Everything was run in QEMU 8.2 without KVM only, never on a real processor. QEMU reads the frame of an `iretq` in ring 3 as if it were ring 0; so forged frames are tried without SMAP, too.

## Where the machine differs from the spec
* `start` is also refused if the process would be the fifth, or if its code or input is too long; `read`, `write` also if the address is not in the process's own memory.
* The disk can report an error, answer 2; one of the text output is ignored, so the text may have gaps. The spec has no such errors.
* `cpuid`, `rdrand`, `rdpid` work in ring 3 and are no requests: "the same run" means: with the same answers of these.

## Order
Next: `Twin` for the base, then the link to Kraken, then the section Time.

    nano/build.sh OUT ../nano; sandbox/build.sh OUT ../nano      # OUT/sandbox.efi
    sandbox/test.py OUT ../nano 120      # in QEMU, about 2 minutes: programs that want out, every edge of every check, and lists of requests made at random; every byte of the disk is compared after each program
    sandbox/obey.py OUT ../nano          # `Obey`, record by record; needs numpy, some minutes
    sandbox/twin.py OUT ../nano          # `Twin`, the same way
    sandbox/demo.py OUT ../nano FILES    # the power cut above; FILES: a checkout of keep_round1_files, whose nano/build.sh, files/nano/build.sh and files/process/build.sh have run for OUT
    sandbox/faults.py OUT ../nano        # planted mistakes must be noticed; 7 minutes
    ./check.sh LEAN ../nano; code/ring3.sh OUT LEAN ../nano      # the proofs; the second needs Kraken
