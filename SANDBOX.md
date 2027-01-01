<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The sandbox: any machine code from the disk, with rights that are given to it
Separate from the trusted screen, where a file never runs: nothing of that one is changed or weakened. Rules: `spec/Sandbox.lean`; code: `sandbox/`.

## On one page
**What is promised.** You type which blocks of the disk a program may read and which it may write, and start it. The program may be any machine code, also a hostile one. Then:
1. every block that it may not write is as it was;
2. it learns nothing about blocks that it may not read, but for the names and contents of the files on partition 1, where the programs lie, and the first block and length of the spaces that it was given;
3. when the prompt is back, nothing of it is left in the memory of the system and of the programs. The firmware may keep copies of blocks, which no program can reach. What it was allowed to write on the disk stays.

And nothing that you type goes beyond the limits that stand on the disk itself.

**What is proved, in Lean.** All three points, for the part that decides (`sys.lean`), if the small part below does what it is told; for any program and any number of commands. The first one also if the power is cut in the middle, if the disk then damages no more than the physical sectors that it was told to write. And that code in ring 3 cannot get out of its own memory, whatever its instructions are, if the processor keeps to the page tables (see "Which code" below); for the instructions in Kraken's model of the processor that is proved, too.

**What is assumed.** That the small part which carries out the decisions (`base.lean`, `ring.S`) does what it is told; that nano's compiler translates `sys.lean` rightly; that the firmware, its drivers, the disk and the processor do what their manuals say. If one of these is wrong, the proof says nothing.

**What is only tested, in QEMU.** Those assumptions: before each step the disks and all memory of `sys` and of the programs are compared with what the proof expects, and the gates out of ring 3, but not the memory of the small part itself or of the firmware. Programs that try to get out; random requests; disks that report errors; and mistakes planted by us, which the tests must notice.

**What is not promised.** That nothing starts later that a program has written: see "What starts at the next boot". Nothing about time: a program may guess something from how long things take. Nothing about a real computer: it has never run on one. An alarm of the hardware (NMI, machine check) stops or resets the machine; while the firmware works, its own handler decides.

## What has to be believed
The whole list, for the three promises above. "Tested" means: in QEMU, an imitation of a computer, never on a real one; and a test shows that something goes well, not that it always does.

| | what is believed | if it is wrong | what tests it |
|---|---|---|---|
| 1 | **The processor** does what Intel's and AMD's manuals say: a program in ring 3 reaches only the memory that its page tables show, and can get out only through our gates. The first half is one line in Lean, `Keeps` ("Which code", below); for the instructions that Kraken knows it is proved, for all others believed. | A program can read and write everything. | Programs that try to get out, one for each way that we know; all 256 interrupts by hand. Not tested: mistakes of real processors (see below). |
| 2 | **`ring.S`**, the piece of assembly that goes into ring 3 and back, about 200 instructions, loads and saves the registers of a program rightly and touches nothing else. No model of a processor that we have knows its instructions, so it cannot be proved now. | A program gets wrong values, or gets out. | The program `keep`: a value of its own in nearly every register, many interrupts, then all is compared. Five mistakes planted in `ring.S` are noticed. |
| 3 | **`entry.S`**, the first instructions and the way to the firmware and back, 26 instructions. It belongs to the trusted screen. | Anything. | `test/gate.py` there; and each test here goes through it. |
| 4 | **The firmware** reads and writes the block that it is told, and no other; it writes only into the memory that it is given; its handlers of interrupts leave our memory alone. | A wrong block is written; or the table of rights changes. | `obey.py`: before each step the memory of `sys` and of the programs and all blocks of two disks are compared with what must be there; not the base's own memory, nor the firmware's. Only for the firmware that comes with QEMU. |
| 5 | **The disk** tells the truth: if it says "written", the bytes are there; if it says "flushed", they stay without power; and if the power is cut it damages only the sectors that it was writing. | After a power cut a block may be damaged that was not to be touched, or something is lost. | Seven power cuts, by killing QEMU; what an imitated disk gets for a flush, for five kinds of disk. Nothing about a real disk. |
| 6 | **The very beginning**: entry.S and `PREP` take the memory, put our code there and start it with the right five numbers; and the firmware's answers at the start are true: how many disks there are, where its functions stand. What the base makes of it is proved. | The machine would not start, or use a wrong disk. | Each test starts so; disks without our mark, two with it, broken tables. |
| 7 | **nano's compiler** makes of our Lean programs machine code that does the same, and that writes only where it may. nano has a proof of this; it is not joined to this system yet. | A decision about a right could be wrong. | `obey.py`: 889 runs of the programs compared with Lean's own answer, all the same. |
| 8 | **Our own short description of the processor**, 20 kinds of instruction, on which the base's machine code is proved, fits the real one. For `kraken_never`, `kraken_typed` and `kraken_blind` it is not needed any more: they stand on Kraken's, which others have written and tested, and what is believed there is Kraken's description. | The proofs about the base would be about another machine. | All tests of the base. |
| 9 | **For "it learns nothing":** the base does the same, whatever lies in a block that the program may not read. Proved for ring 3 and for the base (`kraken_blind`); believed is that the firmware answers the same if the block that it is asked for is the same. | A program could find something out. | `twin.py`: the same run twice, with other bytes in the forbidden blocks: 2700 steps, the same memory. |
| 10 | **Lean** itself checks proofs rightly, with its three usual axioms. | A proof could be none. | Nothing of ours. |

**Which code.** Any bytes, with any instructions, also those that nobody has modelled: division, `lock`, x87, all of SSE and AVX. What an instruction computes is not asked. Believed of each one is only this (`Keeps`, `code/Any.lean`, one line): **it changes a byte of the memory only if the page tables allow the program to write there; and it knows nothing but the registers, the other state of the program, the bytes that the program may read, and what comes from outside, such as the time.** That is what the manuals promise for ring 3. For the instructions that Kraken knows (moving, adding, multiplying, comparing, shifting, jumping, `push`, `pop`, `call`, `ret`, `movs` and `stos` with and without `rep`, about 30 of SSE, AVX and SHA) it is proved, `kraken_keeps`. Instructions that ask something outside, `rdtsc`, `rdrand`, `cpuid`: for "it changes nothing" they are like all others; for "it learns nothing" their answers count as the same in both runs, so what a program learns from them belongs to the time, of which nothing is promised.

**Leave the USB stick in while a command runs.** If somebody changes it just then, and the firmware gives the new one the same handle, place and number as the old one, the new one is written with the rights of the old one. We assume that this does not happen. At the prompt, and in all other cases, the machine stops.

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
2. nothing that the program learns depends on a block that r does not allow to read (its own file and its rights it knows; and nothing is promised for the files on partition 1, see `shared`);
3. afterwards the system is in its start state again: so the same holds for the next program, for ever.

This is `Claim` in the spec. **It is proved there for the rules (`claim`, `proofs/Confined.lean`); for the machine all three points are, with what stands under "Proved" as assumptions.** `never_beyond_the_limits`: a block outside of the limits never changes, whatever is typed and whatever runs.
The backbone is one state, `Safe`: the system waits for a command, no process is there. For the machine three things have to be shown: the start makes it; every step of any code in ring 3 keeps what is outside of its four areas (`box_safe`); every answer of the system keeps the table of rights within the limits (`step`).

## Limits: rights that nobody can go beyond
Block 1 of the disk has a table: what may be read and written at most, by anything that ever runs. It is written on another computer: `sandbox/disk.py IMAGE r:0-92159 w:83968-92159`. It is read once at the start. What is typed must lie within it. No request changes it. Whatever it says, nothing up to the end of partition 1 can be written: the system itself, this table and the partitions stand there. A table that says otherwise, or goes beyond the disk: the machine does not start.
**What may be written must be whole physical sectors.** Many disks have blocks of 512 bytes, but write 8 of them at once: they read 8, change one and write 8. If the power is cut then, all 8 may be damaged, also one that nobody may write. So each `w:`, in the table and typed, must begin and end where such a sector does; else a sentence and the number of blocks. The firmware says how large the sectors are; we take 8 blocks at least, because some firmware says less than is true (seen: 1 for an NVMe disk with sectors of 4096 bytes in QEMU). If a disk writes more than 8 blocks at once and the firmware does not say so, a power cut may damage neighbours. The rights that a program gives to a program that it starts are not checked for this: they lie within its own.
Rights are given at the start only; `grant` in `sys.lean` is the place where a change would go.

## Requests: `int 0x80`, number in rax; answer in rax: 0 yes, or a negative number; all other registers stay
| rax | |
|---|---|
| 0 | finish, status rdi (its low byte) |
| 1, 2 | read, write block rdi (512 bytes, counted from the start of the disk) to, from address rsi |
| 3 | print rsi bytes, at most 4096, at rdi |
| 4 | start another process: rdi points to 304 bytes: address and length of its code, of its input, how many spaces it may read, may write (at most 8), then 8 and 8 spaces, first block and count; numbers of 8 bytes. The starter waits; then rdx is the status, 256 if it was stopped. Four deep at most |
| 5 | flush: 0: the disk was told to put all blocks written before on its medium, and said that it did. Refused without any `w:`. The system does the same at the end of each command, also of one that was stopped |

**The negative numbers are those of Linux (errno):**

| answer | name | when |
|---|---|---|
| -13 | EACCES | no right: to this block; to flush without any `w:`; to give another process more than one has |
| -14 | EFAULT | an address that is not the process's own, or that it may not write |
| -22 | EINVAL | more than 4096 bytes to print |
| -7 | E2BIG | a program: more than 0x1FF000 bytes of code, 1 MiB of input, or 8 spaces of a kind |
| -11 | EAGAIN | a fifth process |
| -38 | ENOSYS | no such request |
| -5 | EIO | the disk, below |

If two are true: the sizes of a program come first, then addresses, then rights. Proved (`proofs/Guarded.lean`): if the address is its own, a read or a write is refused exactly if `serve` refuses it, and then with -13; for a program likewise. Proved for process 0 (`proofs/Asking.lean`): an answer of 0 means that `serve` says yes. Each number for its reason: only tested.

-5: the disk reports an error, or the block did not get there; for 5 also: nobody can tell this disk to flush. After a read that failed the 512 bytes are zeros. The machine goes on. An error while the system itself reads (the start, a program's file) stops it, with `STOP: the disk does not answer`. On USB one error of a write is enough for that: the firmware's driver does not get to the disk again afterwards (tried).
**Flush does not rely on the firmware's function for it.** In EDK2 the drivers for SATA, USB and SCSI answer "done" there and send nothing (found by the session for files). So `base.lean` sends the order itself, through the driver below: FLUSH CACHE EXT for ATA, SYNCHRONIZE CACHE for SCSI and USB; for NVMe and virtio the firmware's function sends it. Seen in QEMU for all five, from what the emulated disk got; on a disk of another kind: -5. Whether a real disk tells the truth is not known to us. **On a disk in the old IDE mode (not AHCI) nothing is written, and 2 is the answer to 2 and 5:** the firmware's driver there looks at the error too early, and a write that failed was answered 0 (seen once on QEMU's `pc`). By its source the same can happen to a read: then the 512 bytes may be zeros, with answer 0. The system says so once, at the start from such a disk. Zeros in place of block 0 or 1 are no mark and no table: then it does not start.

At the start: code at 0x80000000 (read only), input, rsi bytes, at rdi = 0x81000000 (read only), output 16 MiB at r8 = 0x82000000, work 44 MiB at rdx = 0x88000000, rsp its end. rax has that end, too, for no reason; all other registers are 0. All these addresses are the same for every program and no secret. A jump to r15 prints the first rsi bytes at r8 and finishes with status rdi: so code made by nano runs as it is. At 0x801FF100 stand its own rights: two counts, 8 spaces to read, 8 to write.
Files are a matter of the program: the system knows only blocks. The list of all requests of a program is what `play` in the spec goes through; an audit trail would be this list. Nothing prints it yet.

**Programs made by gcc, clang or rustc:** `guest/README.md`: a start piece, a header for these requests, and one script from a `.c` or `.rs` file to a file that runs here.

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
* **Switched off because nothing here needs it, where the processor has a switch** (`begin` in `ring.S`, once at the start; `cpuid` is asked first, since writing a switch that is not there is a fault):

| | why | switch |
|---|---|---|
| transactions (TSX) | In a transaction a forbidden read fails without a trap: nothing is read, but the program is not stopped. Seen by another session on a real Xeon, outside of the box | IA32_TSX_CTRL or TSX_FORCE_ABORT. An older processor that has TSX and neither switch keeps it |
| long waits (`umwait`, `tpause`) | not needed; an interrupt ends them anyway | IA32_UMWAIT_CONTROL: 4 ticks of the clock at most |
| `cpuid` in ring 3 | tells which processor it is; now a fault | AMD: CpuidUserDis, if `cpuid` offers it. Intel: only for the models 0x8E and 0x9E, since `cpuid` does not say whether the switch is there |

  **Tested:** `switches.py` plays the answers of ten processors to this piece of code: it writes the right number to the right switch, and never one that is not there. QEMU has none of them: there the whole test shows only that nothing else has changed. **Not tested: any real processor.** The numbers of the switches were looked up, in Intel's manual and in Linux's `msr-index.h`; the places stand in `ring.S`. Only AMD's bit in `cpuid` (leaf 80000021, EAX, bit 17) is still from memory. Waits for the T480: its model number, and that `cpuid` and `xbegin` in a program then do what they should.
* **What a program leaves behind:** flags, x87, SSE, AVX, MXCSR and segments are set anew before the system goes on; the next program gets zeros and the state after a reset (`mark`, `x87`, then `clean` in the tests), and zeros in all of its memory.
* **Which disk.** Only one whose first block begins with `SANDBOX DISK` (an old partition table, MBR, in the same block); two of them, or none: STOP. So no other disk is written. **And if the USB stick is changed?** The base finds the disk once, at the start. Up to e284b6283 it then used what it had found for ever: another stick, put in at the prompt, was read and written with the rights of the first one, also a stick without our mark, or one whose own limits allow nothing. An independent reader has found that. Now the base asks the firmware for the disk again before each block that it reads or writes (HandleProtocol with the handle from the start): if the firmware does not know it any more, or gives another place for it, or if it is a partition and no whole disk: STOP. `sandbox/swap.py`: 12 changes in QEMU, at the prompt and while a program writes, with xhci and ehci: STOP, and no byte of the second stick changes; before the repair four of them failed. Assumed, in `Calls` (`proofs/Disks.lean`): a disk whose handle still leads to the same place, and which takes its old number (MediaId), is the same disk. So these are not covered: a change between the question and the write; a firmware that gives a new stick the handle and the place of the old one. Against the second at the prompt: at each command `sys` reads blocks 0 and 1 again, and the mark, the end of partition 1 and the limits must be the same as at the start, or it stops (`looked_again`, `proofs/Letters.lean`; that it does not stop without need is only tested). `swap.py` on a base without the question by the handle: this look alone stops all 12, too. So what is left is a change while a command runs, if the firmware gives the new stick the old handle, place and number. A flush is not looked at in this way; it changes no block.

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

## What starts at the next boot
**The gap.** A program with `w:3` may write anything on partition 3, also a FAT32 volume with a file `\EFI\BOOT\BOOTX64.EFI`. Which file is started when the computer is switched on is decided by the firmware, not by us. Found by the second reader and tried in QEMU: with a healthy partition 1 our system starts. If the firmware cannot read our file there, it starts the one on partition 3, in ring 0, with all rights. Another firmware may choose otherwise from the beginning, and in another computer the same stick is an unknown stick. That partition 3 has the kind 0xDA ("no file system") in the table does not help: this firmware does not ask for it. No theorem is broken: block 0 and partition 1 stay as they were, and that is all that they say.

**Until it is closed:** start the stick only in a computer of your own, whose firmware is told to start partition 1; if anything else than our system appears, switch off.

**What should be promised:** at no start is anything run that a program in the sandbox has written. The ways to it, none of them built or tried:

| way | what it stops | what it costs |
|---|---|---|
| **1. Encrypt all that a program can write** (LOGIN.md) | On the disk lies only what AES makes of it, and no program sees that. No firmware can find a volume there that a program has planned. It holds in every computer | Nothing beside the log-on. But only if a program can write nowhere else: with a partition for exchange that is not encrypted, the gap is back. And the key must stay secret |
| **2. Workspaces that are in no partition**: the table in block 0 names only partition 1; the limits in block 1 name the workspaces, and one types block numbers | A firmware looks for volumes in the whole disk and in the partitions of the table, and block 0 cannot be written. Also for other kinds of volume than FAT | A change in `disk.py` and in the tests, none in the machine code. One types `w:86016-88063`, not `w:3`. Another computer does not see the workspace by itself, and may call the space free. To be tried: the file commands with block numbers; and leave out the last blocks of the disk, where a second partition table (GPT) could stand |
| 3. The first block of each workspace is not writable and is no FAT boot block | FAT only; other volumes (CD, ext) begin elsewhere | The file commands and their proofs: their volume begins one block later. `w:3` for a whole partition goes no more. More work than 2, and it stops less |
| 4. Secure Boot with a key of one's own, and no other key | Any file without our signature, wherever it lies | Set up by hand in each computer; our own file must be signed each time it changes. In a computer with the usual keys, a program can write an old loader that is signed by others. Does not help in other computers |

**Proposed:** 2 now, as it needs no new machine code; 1 when the log-on comes, and then no `w:` outside of the encrypted part; 4 is good beside them on a computer of one's own, but not alone.

**What could be proved then.** For 2: `sys` looks at the start whether each `w:` of the limits lies outside of all partitions, else it stops; then a theorem says that no block of any partition ever changes. Believed would be: a firmware starts only files from volumes in the whole disk or in a partition of block 0. For 1: a theorem says that each block that a program writes goes to the disk as AES output; believed would be that nobody without the key can plan what comes out.

## Time
**Nothing here is a theorem, and nothing of it was measured.** "It learns nothing" is about what the processor and the base give to a program, not about how long things take. No part of the safety rests on a secret (no token, no hidden address): what leaks through time can reveal data, but never raise a right.

**What helps already, and is proved.** While a command runs, the base never reads a block that the typed rights do not allow, but for blocks 0 and 1 and partition 1. So the bytes of such a block are not in our memory at all, and the base's own way cannot depend on them: two machines that differ only there are in the same state after each step (`kraken_blind_line`), so they also make the same number of steps. What is left is below the instructions: the caches, the branch predictor, the firmware, the disk.

**Whom this is about.** Two cases, for within one command a parent has all rights of its child.
1. A program that may read a secret starts a hostile child with fewer rights. The secret then lies in the memory, and its traces may lie in the caches, while the child runs.
2. Two commands, one after the other. The first may read a secret, the second may write or show. What the first left in our memory is gone (`clean`, before each prompt); what it left in the caches, the predictor, the firmware's own buffers and the disk is not.

**Which clocks a program has.**

| clock | state |
|---|---|
| `rdtsc`, `rdtscp`, `rdpmc` | taken away: in ring 3 they are faults (cr4.TSD on, cr4.PCE off); tested in QEMU, the programs `clock` and `pmc` |
| counting its own loops | left. Alone it is no clock: only one program runs at a time, so it needs an event from outside to compare with |
| the interrupts of the firmware's timer | left, and they are that event. ring.S sets `ds`, `es`, `fs` and `gs` anew each time a program goes on. So a program can put 0 into `gs`, count, and see when it has changed. This follows from the text of ring.S and was not tried. ring.S is not to blame: the processor itself clears some values there (1 to 3) on the way back to ring 3, and a clock was built from that: Zhang and others, "SegScope" (HPCA 2024) |
| its own requests | left: how many loops fit between two ticks tells how long an answer took, but only roughly |
| the end after 10 seconds | left: how far a program came until then can be seen on the screen |
| other instructions that show the time, such as `rdpru` (AMD), `tpause`, `umwait` (Intel) | open: whether cr4.TSD stops them has to be looked up for the processor that is chosen |

**What takes longer or shorter.**

| what | depends on | a secret? |
|---|---|---|
| a refusal | the number that was asked for, and the table of rights; the block is not read | no. Whoever asks may learn its rights; they are no secret |
| reading or writing a block | the disk: a block that was read a short time ago comes faster | yes, in both cases: which blocks somebody read, not what is in them |
| a copy, a text, the start of a child | how many bytes, which the program itself has said; and what is in the caches | the caches: yes, in case 1 |
| looking for the program's file | the directory and the length of the file on partition 1 | no: nothing is promised about partition 1 |
| the firmware at an interrupt | keyboard, console, its own events | a little: that somebody is typing |

**What is cheap to take away.** Before each prompt, and each time another process goes on: empty the first cache (IA32_FLUSH_CMD) and the branch predictor (IA32_PRED_CMD), where the processor has them; before the prompt all caches, too (`wbinvd`). Nobody waits for that at the prompt. It is not built. It would come into ring.S, which is not proved; a test can show that the instructions are there, hardly that they are enough. `verw` before each way into ring 3 is there already; it empties some small buffers on some processors.

**What is not cheap.** The cache in the disk: no order that we know empties it. The interrupts: without them no Ctrl-C and no end after 10 seconds. A fixed time for each answer would hide how long the disk took, but it must be longer than the slowest answer, and each request would then cost that much. See Ge, Yarom, Chothia, Heiser, "Time Protection" (EuroSys 2019).

**What only the owner can decide.**
1. Against whom? A program that listens to one that means no harm: the cheap things above help much. Two programs that work together, one that sends by being fast or slow, one that listens: only fixed times help, and never fully. Proposed: the first; the second is not promised.
2. Is a slow disk worth it: fixed times for requests, always, never, or only for a program that runs under a secret? Proposed: never, for now.
3. May a program know the time at all? There is no request for it today. Some programs need one.
4. Which processor? What it can empty, and which clocks it has, differs from model to model.

**What could be proved.** Not how long something takes: no model that we have says it. But this, in a small theorem over an assumption: if the time of a step depends only on the state and on what is hidden in the processor and the disk, and the hidden part was the same at Enter, then the times of two machines that differ only in forbidden blocks are the same. The rest would be to believe that the hidden part is really emptied.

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
* `machine_blind` (`proofs/Kin.lean`): **the same for the base's machine code.** From any place between two records on, while a command runs: two machines with the same registers and the same memory, whose disks differ only in blocks that the typed rights do not allow to read, are after each record at the same instruction again, with the same registers and the same memory, up to the prompt or a stop. Proved with it, for each call of the firmware in such a run: a block that it is asked to read is one that the rights allow (`reads_typed`). It does not need `Twin`; what it assumes instead stands in `Pair`: the same question to the firmware has the same answer in both, if the block that is asked for is the same; and record 9 gives the same memory in both (`twins`, below). Not covered: firmware whose answer depends on another block, for example on one in its cache; and time.
* `machine_blind_line` (`proofs/Loading.lean`): **the same from the Enter key on**, so also while the line is read and the file of the program is looked for and loaded. For this the typed rights are not asked, for the file may lie where the program itself may not read. So the two disks must be the same in more blocks (`shared`): those that the typed rights allow to read, blocks 0 and 1, and partition 1, where the files lie. Every other block may differ. Proved with it: in all these rounds the base is told to read no other block (`command_asked`), and to write none before the program runs (`command_writes`). **What this does not promise: that the names and contents of the files on partition 1 stay secret from a program without the right to read them.** Whether a file is found, for example, depends on the directory. No program can write partition 1. `Entered`, what is assumed of the line, is met by a real one, `r:2 w:2 S a x` (`entered_met`, `proofs/Pressing.lean`).

* `typed_starts` (`proofs/Starts.lean`), for any program file: from Enter on, the program file is found and read in 3877 rounds at the most, and the process begins with exactly its bytes, the typed words, its rights, and zeros elsewhere; or the prompt is back, and it is said why: over the limits, no such file or a damaged table, empty, too long, a volume larger than its partition, too much to read. `typed_program` says it with one definition, `Sandbox.program` (`spec/Program.lean`). `found_reads` (`proofs/OnlyReads.lean`): until then only blocks of partition 1 are read and nothing is written, whatever the typed rights are. Details: `FILES.md`, "From the typed line on". For this `Obey` says one thing more: program 3 (`fat`) gives what `Fat.m` gives.

* `prompt_blank` (`proofs/Swept.lean`), the third point: at each prompt all of the memory of `sys` and of the four processes is 0, but for the places in `Stays`: what the start has found out, the limits, the page tables, the last key, and the text of the prompt. The disk is not in it: what a program was allowed to write stays; so do the letters on the screen. `End` (`proofs/Alone.lean`) joins it to a command: after each round the command goes on, or the prompt is back and nothing is left. It is made true by `clean` in `sys.lean`, which writes the zeros; that costs about 0.13 s at each prompt in QEMU.

About ring 3 (`code/ring3.sh`; `code/Any.lean`, `code/Ring3.lean`), for any processor with `Keeps`: `obeys`: whatever code runs as a process, record 9 keeps to `Obey`: all outside of its own 64 MiB and its context stays as it was. `twins`: it keeps to `Twin`, also if the firmware's memory differs; assumed there: ring.S makes the state of the program from its context, and the context from the state, always in the same way. That the page tables are at their place, and that `boxtables` said yes to them, is proved, not assumed (`Right`). `Keeps` can fail (`keeps_fails`: a processor that writes to address 0 whatever the tables say), and it is met by an instruction that Kraken does not know (`divides`: `div rbx`; 7 by 2 is 3, and 1 is left). `kraken_keeps`: by all that Kraken knows.

An interrupt does not disturb a process (`code/Crossing.lean`): `held_start`, `held_still`, `held_on`: if `sys` leaves the registers and the memory of a process alone between two records 9, the process goes on as if it had not been stopped: registers, flags, next instruction and memory are those of one run from the start, over any number of interrupts; a run of steps of Kraken, and of rounds where an instruction with `rep` was interrupted.

**Assumed: `Crossed`** (`code/Crossing.lean`), one sentence about ring.S and the processor: ring.S puts the registers of the context into the processor and those of the processor back, and between the process makes steps of Kraken; the last one may be left half done.
- Why it is not proved: Kraken has no words for `iretq`, `xsave`, `xrstor`, the control registers, `lgdt`, `lidt`, `ltr`, `lldt`, segment registers, `popfq`, `fninit`, `verw`, `rdtsc`, nor for the trap. Those are the greater part of ring.S; a model of them, written for this proof, would itself be an assumption.
- What tests it: the program `keep` (`sandbox/programs.S`, in `sandbox/test.py`): all registers but the counter, the wide registers and the flags have values of their own, through interrupts in a loop, then in the middle of `rep movsb`; at the end all is compared. In a longer run than the one in the tests, counted in QEMU's log: 41 interrupts of the clock in the loop, 657 in the middle of `rep movsb`, 100 in the rest, all well. Three mistakes planted in ring.S are noticed. Only in QEMU, without KVM.
- If the number is 128, the process stands at the two bytes `CD 80`. So `Crossed` is false for an `int 0x80` with a prefix, and if a device had the number 128 for its interrupt: `sys` would take that for a request of the process, and look at its rights as for any other; which numbers the firmware gives to devices is not looked at.
- **An interrupt or a fault in the middle of `rep movsb`:** for Kraken that is one step; a processor makes it in rounds and may stop between two of them. `code/Rep.lean` has a word for that: a `round` is the same instruction without `rep`, after it rcx is one less, and the instruction is still to come. `Crossed` allows any number of rounds after the whole steps (`part`). `obeys`, `twins`, `crossed_obeys` and `held_on` hold with them. Kraken knows `rep` only in front of `movs` and `stos`. Not proved: that the rounds and what is left of the instruction together give the same as Kraken's one step.
- `Crossed` is false if a process runs an instruction that Kraken does not know. For such a process there is `Passes` (`code/Ring3.lean`): the same for any processor with `Keeps`; `obeys`, `twins`, `machine_always` and `machine_typed9` stand on it, and `Boxed`, the assumption of `kraken_never`, follows from it (`boxed`, `code/Always.lean`). `Crossed` is still needed where it matters what a process computes: for our own programs that write files, and for `held_on`.
- What Kraken does not know and an interrupt does change: the segment registers ds, es, fs, gs. A process that loads 0 into one finds the data segment there after an interrupt.

The base calls ring.S rightly: `does_ring` (`proofs/Rings.lean`), `does_ring9` (`code/Crossing.lean`): at record 9 for process j, with its page tables there (`Right`), the base's machine code gives ring.S the place of the context, the real place of the page tables and the way back, or the machine stops. After it, the memory of `sys` is exactly what `Crossed` says, no disk has changed, and `Obey` holds. The marks that the processor makes in the page tables (used, written) are gone again: nano's tables have none (`tables_clean`), so taking the two bits out of each entry gives back the same tables. Assumed for that, `Back` in `proofs/Disks.lean`: ring.S changes nothing of the base's own memory in the window, and in the page tables only those two bits.

About the machine code of `base.lean`, on the short processor of `proofs/Machine.lean`: `does_these` (`proofs/Called.lean`): the records 1, 2, 3 and 11 (copy, write a number, run a program of nano, zeros), and how a record is read and its code found, do what `Obey` says, or the base stops; they write nowhere else, and no code is written. For record 3 it is assumed (`Ran`) that a program which ends well gives what its Lean text says, that it writes nowhere else but in its place for output and its own place to work, and one that does not end well only in the second: the claim of nano's compiler. That the output of `sys` fits into its 2 MiB is proved from its text: at most 540000 bytes for any input (`m_short`, `proofs/Short.lean`); behind that place lie the numbers of the base on which all rights hang. That the output of the other programs fits into their 16 MiB is assumed; with today's nano no output has more than 2 MiB (its theorem `NanoMain.out_le`). **The build is for nano's commit cdec48c6 only,** and `build.sh` stops with any other. For zeros the length must be a multiple of 8: the base writes 8 at a time. `sys` gives no other lengths (`Fit`, proved). That Kraken's processor does the same with the bytes as the short one: `exec_ok`, for `kraken_never`.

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

**All of it together: `machine_never`** (`proofs/March.lean`), `machine_always` (`code/Always.lean`): the base's machine code, from its first instruction on, stops before its loop, or comes to the loop; and then after each record, for any number of records, whatever keys, programs and processes do, each block of each disk is as it was at the start, or the disk itself allows to write it: its first block has our mark, its table of limits allows the block, and the block lies behind partition 1. If the machine stops in a record, no disk has changed in that record. `step`: one record, of whatever kind, is one step more in a round of `sys`, so all that is proved of `Rounds` and `Part` holds for this machine. `orders` (`proofs/Neat.lean`): what the base must be able to rely on, `sys` keeps: the page tables are there at each record 9; the length of 11 is a multiple of 8; 13 stays in the window of BOSS; and `sys` runs again only with the last record of an output. Assumed: all that this section calls assumed, and nothing more. The theorem looks at the disks between two records, not in the middle of an order to write: for that there is `never_cut`, with `Dark`. It is about the short processor of `proofs/Machine.lean`; `kraken_never`, below, is about Kraken's.

**And with the rights that were typed: `machine_typed`** (`proofs/March.lean`), `machine_typed9` (`code/Always.lean`): from the moment at which the typed rights are given (state 17 of `sys`) up to the next prompt, or to a stop, after each record: a block has changed since then only if these rights allow to write it, on a disk with our mark; and in a round in which no process asks (every state but 8 and 12) nothing changes at all. It is `typed_writes`, carried to the machine code by `step`. The typed rights are here the table that `sys` has made of the letters (`Sys.typed`); what the letters mean: the next paragraph. For a power cut there is `typed_only`, of rounds: the first round after which it can be used is any `Head` of the machine.

**On Kraken's x86-64, byte for byte: `kraken_never`** (`code/Sand86.lean`, by `code/sand86.sh`): the processor is Kraken's model, not the short one of the proofs, and the bytes are those that `sandbox/base.lean` writes. From the first instruction on, after any number of steps, also in the middle of a record: each block of each disk is as it was at the start, or that disk itself allows to write it; and the machine has done nothing that it must not (`Alive`): no access to memory that is not there, no fault, no bytes that are no instruction, no question to the firmware that the assumptions do not speak of. That holds after a stop, too: `stops_there` (`proofs/Stops.lean`), `stopped_still`: once the base has decided to stop it asks the firmware for one text on the screen, touches no disk, and jumps to the same place for ever. (Up to e284b6283 the theorem ended with "or it has stopped" and did not say that the stop lies on the run; so it said nearly nothing. Found by an independent reader.) A call of a program of nano is a run of its bytes, by nano's theorem about its compiler.
`kraken_typed`: the same for the typed rights. The machine is at the head of its loop, and the round begins in which they are given; after any number of steps from there only blocks have changed that they allow to write, on a disk with our mark, or this held until the prompt was back. `kraken_typed_line` (`code/Line86.lean`): the same from the Enter key on.
`kraken_blind` (`code/Two86.lean`): two machines in the same state, all registers and all of the memory, while a program runs; their disks may differ in every block that the typed rights do not allow to read. After each step they are in the same state again, up to the prompt. Assumed (`Twins`): the firmware, ring.S and the processes answer the same in both, if no block is asked for that is different; what comes from outside, for example the keys, is the same. That no such block is asked for is proved. `kraken_blind_line` (`code/Line86.lean`): the same from the Enter key on, with `shared` in place of the typed rights, as `machine_blind_line` above.
What is assumed there, in one place each: `Gate`, the answers of the firmware (`Reply` and `Gives`); `Enter` and `Begun`, what ring.S does; `Loaded`, the start: the bytes, the memory and five registers are as entry.S leaves them, a process keeps to its box (`Boxed`), nano's compiler has made the programs, and what they give is what our Lean functions say (`Programs.sem`: for `sys`, `show` and `words` nobody has run nano's proof tool); no code of ours lies at the addresses of the gate and of BOSS, and these are different. Kraken has one flat memory and no interrupts: what an interrupt of the firmware does between two of our instructions is not looked at. `gate_met` (`code/Met86.lean`): to each question there is an answer as `Gate` wants it, if CopyMem is another function than the others that are called and no address of our memory is also one of BOSS (`Fair`). In record 14 the firmware itself names the functions, and nothing says that none of them is CopyMem; so what a copy brings is assumed for the other calls only (`Flushing`, `proofs/Disks.lean`). `gate_writes`: a write that succeeds, by a firmware that also has a handle for a partition on the same disk, through which the new block shows, too. `ring_met`: the same for ring.S, if a process that does nothing is allowed. `loaded_met` (`code/Loaded86.lean`): such a start can be built: a small firmware with one whole disk and a partition on it (`small`), and a state of Kraken with the base's bytes, tables and memory. Open there, as for the trusted screen: that nano's compiler, as a function in Lean, gives six programs of at most 1 MiB for our texts (`made`), and what they mean (`sem`). `it_runs`: from this start there is a run of every length. Not proved: that one of them comes to the prompt.

**Could the assumptions about the firmware contradict each other?** Then all that comes behind such a call would be true for no reason. `gate_met` rules it out for every question in every state with our memory in it, but its answer is an error for all but copies. The base stops after most errors, so this alone said little. `code/Good86.lean` has the answers "it is done" (0 in rax), one line for each kind of question:

| question | an answer that `Gate` allows |
|---|---|
| ReadBlocks | the block is in the buffer (`gate_reads`) |
| WriteBlocks | the block is on the disk (`gate_writes`, `code/Met86.lean`) |
| AllocatePages | the memory is there (`gate_rooms`) |
| LocateHandleBuffer | the disks and their names (`gate_devs`) |
| HandleProtocol | disk `i` (`gate_opens`); for other protocols any place (`gate_places`) |
| WaitForEvent, ReadKeyStroke | any event, any key (`gate_events`, `gate_keys`) |
| CopyMem | the bytes (`gate_met`) |
| all others: watchdog, screen, SetMem, Stall, `note`, interrupts, what record 14 calls | any number in rax (`gate_says`) |
| `begin` of ring.S | (`ring_met`) |
| `enter` of ring.S | every memory that `ring` allows and that differs only in the 288 MiB of `sys` (`enter_any`) |

They want a firmware whose functions are all different and whose disks have different names (`Apart`); `small` is one (`small_apart`). `gate_reads`, `gate_rooms`, `gate_devs`, `gate_opens`, `gate_places`, `gate_events` and `gate_keys` do not speak of calls of record 14 (`Flushing`). Not shown: a whole run in which all calls succeed, up to the prompt; and that the processor's own part of `ring` (`Crossed`) can be met for each process.

**Can these promises be broken at all?** `proofs/CanFail.lean`, `Until.fails`, `blind_fails`: for the promise of `machine_never`, `machine_typed`, `machine_blind` that it is false for a bad outcome before a stop, and for the typed rights and "it learns nothing" on Kraken for one before the prompt; `kraken_never` has no such "or" any more: it speaks of each state of the run; `write_fails`: where the machine asks the firmware to write a block that is not allowed, `Flows` is false. They do not show that the assumptions can be met.

**Is a promise fulfilled already where it begins?** Then it says nothing. Up to d1e791329 this was so in two places, my mistakes, the first found by the second reader: (1) `kraken_typed_line` and `kraken_blind_line`, if the run begins at Enter: "or the prompt is back" was true there, for `sys` waits for a key then, too. (2) `machine_never`, `machine_always`, `machine_typed`, `machine_typed9`, `machine_blind`, `machine_blind_line`: "after each of the next `n` records" did not ask that a record has been done. What was proved of each single record, and `kraken_never`, did not suffer from it. Now a prompt has an empty line (`Waits`), and each step is one record later (`Later`). One line for each:

| theorem | why it is not fulfilled at the start |
|---|---|
| `kraken_never` | it has no end: it speaks of each state |
| `kraken_typed` | it begins in state 17, no prompt: `not_ended` |
| `kraken_blind` | it begins while a program runs, no prompt: `not_ended` |
| `kraken_typed_line`, `kraken_blind_line` | at Enter the line is not empty, later it is no prompt: `line_not_ended`. Both can fail: `typed_line_fails`, `blind_line_fails` |
| `machine_never`, `machine_always` | `safe_start` (this and the next ones in `proofs/CanFail.lean`): the end does not hold at the head of the loop where one stands |
| `machine_typed`, `machine_typed9` | `each_start`, and for the typed rights in it `till_start` |
| `machine_blind`, `machine_blind_line` | `kin_start` |
| `command_reads`, `command_asked`, `command_writes` | they have no end: they speak of each round of the command |
| `loop_ok`, `never_until` | they end with a stop, and the head of the loop is none: `not_over` |

**Each promise is said of any machine; ours keeps it, bad ones do not.** `proofs/Claims.lean` and `code/Claims86.lean`: the machine is the parameter of each `Claim..`; `.._ours`: ours keeps it; `.._bad`: a machine that does the forbidden thing only once does not, for every step or record `j`: `j = 0` is the first one, any other a later one. All of them are proved for each start of which the promise speaks.

| promise | parameter | bad at once | bad later |
|---|---|---|---|
| `kraken_never` (`never_bad`; for a start that exists: `small_never_bad`) | what step `k` does | our own machine, but step 0 changes block 0 of a disk | the same in step `j`, any number, also after prompts and in later commands |
| `kraken_typed` (`typed_bad`) | the same | step 0 changes a block that the typed rights do not allow | step `j`, before the prompt is back |
| `kraken_typed_line` (`typed_line_bad`) | the same | step 0 after Enter | step `j`, or from any later round of the command on |
| `kraken_blind`, `kraken_blind_line` (`blind_bad`, `blind_line_bad`) | the same | step 0 goes another way if a forbidden block holds a certain text | step `j` |
| `machine_never`, `machine_always` (`never_bad`) | what is done with one record | block 0 is changed with the first record | with record `j` of the round |
| `machine_typed`, `machine_typed9` (`typed_bad`) | the same | a block that is not allowed, first record | record `j` of any round of the command |
| `machine_blind`, `machine_blind_line` (`blind_bad`, `blind_line_bad`) | what two machines side by side do with one record | a forbidden block is copied to one that may be read | with record `j` |
| `command_writes` (`writes_bad`) | which disks the machine may have at a head of the loop | a changed block when Enter is pressed | in any later round of the command |
| `never_cut` (`cut_bad`) | what round `i` of `sys` does | our own system, but round 0 changes block 0 | round `j`, any number |

What this does not cover: `kraken_typed`, `kraken_blind` and the like end with the prompt; what comes after it is forbidden only by `kraken_never`, and by the next command's own promise. "Later" is within one round for the `machine_` theorems (a round has at least 4 records). And that the starts exist is shown for `kraken_never` (`loaded_met`); for `kraken_typed_line` and `kraken_blind_line`, when Enter is pressed (`enter_met`, `code/Press86.lean`); and for `kraken_typed`, three rounds later, when the rights are given (`typed_met`; the rounds are in `proofs/Worded.lean`, `Reread.lean` and `Given.lean`). These are explicit states of Kraken with the memory of `sys` as it is after 25 and 28 rounds and the line `r:2 w:2 S a x`; the promises can be broken there, too (`small_line_bad`). It is not shown that Kraken comes to these states from the start; and for `kraken_blind`, which begins while a program runs, there is no such state yet.

One thing the `machine_` theorems still do not say: that the head of the loop which they speak of next is the very next one. For that there are the theorems on Kraken, which leave out no state. The theorems about the file commands (`Cuts`, in `code/Machine86.lean`) are looked at in the same way by the session for files.

**What the letters mean** is written in `spec/Typing.lean`, about 80 lines: `8-20` are the blocks 8 to 20, both with them; one digit, 1 to 4, is a partition; a number has 1 to 12 digits; refused are `20-8`, a missing number, a number behind the end of the disk, a partition without blocks or beyond the disk, another letter than `r` and `w`, a ninth right of a kind. The same right twice is no mistake. What one may not expect: `r:03` is refused, `r:3-3` is block 3. `typed_line` (`proofs/Enter.lean`, with `proofs/Letters.lean`): Enter is pressed, and the line has 1 to 200 letters; three rounds later `sys` is in state 17, where `machine_typed` begins, and the typed rights are exactly those of the spec, no block more and none less; or, if the spec refuses the line, the prompt is back. The partitions are those of block 0 of our disk, the last block is the one that `sys` knows. `line_means`: which of the two sentences is said. `words_ok`: nano's `words` cuts the line at its spaces. Assumed: `Obey`, which now says also of `words` that it gives what its Lean text says (nano's compiler, as for the others); that no letter of the line is 0; that the disk has fewer than 2^64 blocks. `typed_keys` (`proofs/Keyed.lean`) begins at the keyboard: a new prompt has come, then the keys came, one after the other, then Enter; and the line is the one of these keys by the spec (`press`: Backspace takes the last letter away, a letter is put behind, up to 200, other keys do nothing). Each new prompt begins with an empty line (`fresh_empty`), and no letter is ever 0, so here that is not assumed. A key is what stands in cell 2 when `sys` runs; `key_there` (`proofs/Pressed.lean`): the base puts the letter there that the firmware's call has left, or 0 if the call did not come back with 0. Assumed: that the firmware reports the key that was pressed. The two are not joined into one theorem: `typed_keys` speaks of the rounds of `sys`, `key_there` of one piece of the machine code. `sandbox/letters.py` reads lines, two thirds of them hostile, in three ways: in Python, by the spec, and by `words` and `rights`; 20000 lines, no difference. 200 such lines typed in QEMU, with typing mistakes that Backspace takes away: each time the right sentence or a program that runs, and the disk as before.

A partition whose kind is 0 in the table is an empty entry, whatever its numbers are: it is refused like one that is not there. The other kinds are not looked at.

**Planted mistakes that a proof must notice:** `sandbox/proof_faults.py`: 63 of them, in the machine code of the base and in `sys.lean`; for the base also in the proof's own text of that piece of code, so that not only the line `this is the code` breaks. One stop of the base was found to be needed by no theorem: that of record 9 for places outside of the memory of `sys`. `sys` never gives such a record (`orders`); the stop stays, as a second lock. `sandbox/byte_faults.sh`: a wrong byte, `sar` in place of `shr`: only the comparison with Kraken's bytes can notice it (`checked`, `SandBytes`), and it does.

**If the firmware says a wrong size or a wrong physical sector.** `machine_never` uses neither: what may be written hangs only on blocks 0 and 1 of the disk itself. So:
- Size too large: the limits and a right may name blocks that the disk does not have. An order for one goes to the firmware, which must refuse it (row 4 of the page); no other block is allowed by it. Size too small: the machine stops at the start, or refuses rights that would be good.
- Sector too large, or a wrong first sector: rights are refused that would be good, or allowed at borders that are none; the second is as bad as the next line.
- Sector too small (we take at least 8 blocks): as long as the power stays on, nothing. If it is cut during a write, the disk may damage the whole real sector, so also blocks beside the right, and beside the limits, up to the size of the real sector; just behind partition 1 that can be the end of partition 1. `never_cut`, `limits_hold` and `typed_only` stand on this number. Against that: leave a gap in the limits, as large as the largest sector one expects.

**Not proved:** that the firmware gives the same answer in both machines (`Pair`). Of the third point, for what `ring.S` keeps for itself: only tested. The firmware's drivers may keep a copy of a block in their own memory; that memory is not in the page tables of any process.

**Kraken knows nothing of the bits "accessed" and "dirty"**: a processor writes them into the page tables while a process runs, so there the tables change, and `Obey` would be false for record 9. `base.lean` therefore makes them 0 again after each run. That these bits do not change where an address leads is assumed (Intel SDM 3A, 4.8). Found by reading the RAM of the machine (`left` in `test.py`), not by a proof.

**`Obey` is tested as it is written** (`sandbox/obey.py`): QEMU stops before each record, and all 288 MiB and all blocks of two disks are compared with what the record may change. The gates, segments and task state in BOSS are compared, too, but for three marks that a processor writes there (`busy`, `accessed`). Every third read for a program is made to fail. Lean runs nano's programs once more on the same inputs, and must give the same outputs. A disk in `Obey` is a whole disk: the firmware offers each partition as one more, which `sys` leaves alone. **`Twin`** (`sandbox/twin.py`): one run is recorded and played twice, with the same clock, keys and interrupts, once with other bytes in the blocks that the command may not read. Before each record the registers and all of our memory, also that of the base with its buffer, must be the same in both: that is what `Pair` assumes, too. No read fails in this test.

### Do the statements stay what they are?
Lean checks proofs. It does not notice when a main theorem is made to say less and is then proved (`.. or True`). So `pins/` has, for each main theorem of `check.sh`, `code/ring3.sh` and `sand86.sh`, its statement as Lean prints it (`*.says`, to read), and a hash of every definition below it, down to Lean's own library (`*.defs`; nano's and Kraken's are in there, too). These three scripts compare at their end and stop at a difference. A wanted change: `PINS=new` before the script; then the new text shows in git. `pins/faults.sh`: 11 of 11, among them `or True`, a definition two steps below, a missing theorem, an axiom in its place, and `given_met` with `or True`. What this does not do: say whether the statements are the right ones; for that somebody must read them. The hash has 64 bits and is against mistakes, not against forgers.

## Trusted, not proved
`ring.S`, `entry.S`, the firmware and its drivers, `PREP`, that the processor walks page tables and uses gates as nano's `walk` and `call` say, and nano's compiler as in `ASSUMPTIONS.md`. Assumed of the firmware: it leaves our page tables, BOSS and the switches of the processor alone, but for cr4 and XCR0, which are looked at. Not looked at: devices that write to memory by themselves; an SMI in the switch; Rowhammer from a process's memory against the page tables; the branch predictor against `sys`. Everything was run in QEMU 8.2 without KVM only, never on a real processor. QEMU reads the frame of an `iretq` in ring 3 as if it were ring 0; so forged frames are tried without SMAP, too.

### Each assumption: can it be true, and is it true of our machine?
An assumption that no real machine meets makes a theorem say nothing. So for each one: a witness (some machine in Lean that meets it), and what has been tried on the real image.

**How to read the memory in all these theorems:** the real one, but without five bits that the processor writes into BOSS by itself: "busy" (byte 0x802D, bit 1) and "accessed" (bytes 0x800D, 0x8015, 0x801D, 0x8025, bit 0). Taken with these bits, `Passes.beyond`, `Crossed.beyond` and `Boxed` are false at the first program: seen in QEMU, 0x8018 and 0x8028 change then, and never again. That leaving them out does no harm is no theorem: nothing reads them while LeanBox runs but the processor. With `level/way.S` the marks are made before the first program, and this line can go.

| assumption | witness in Lean | on our image |
|---|---|---|
| `Programs.made`: nano's compiler, the Lean function, gives these programs | none | **true**: run on all six texts, the same bytes (`sandbox/made.sh`) |
| `Programs.low`, `high`, `bytes`, `Loaded.table` | `loaded_met` | true for the programs (`made.sh`) |
| `Programs.sem`: what they give is what our Lean functions say | none | not proved for any of the six (nano's proof tool, `Testing/trialexport`, has not been run on them); tried on 187 inputs of one run (`again.sh`) |
| `Loaded`: the other lines (memory, five registers, names) | `loaded_met`, if `made` and `sem` hold | the work of entry.S and `PREP`: not compared one by one |
| `Away`: no code of ours at the gate and in BOSS | `loaded_met` | by the addresses |
| `Gate` (`Reply`, `Gives`): the firmware | `gate_met`, and for "it is done" the table above | our memory, the base's own too, and all blocks: `obey.py` |
| `Begun`: `begin` of ring.S | `ring_met` | not tried alone |
| `Enter`, `Back`: `enter` of ring.S | `enter_any` | `obey.py`; of the base's own memory only its numbers changed |
| `Boxed` | only a machine whose processes do nothing (`small_boxed`); otherwise from `Passes` and `Keeps` (`boxed`) | `obey.py` |
| `Passes`, `Crossed` for a process that does something | **none** | the program `keep` |
| `Keeps`: an instruction of ring 3 writes only where the tables allow | `kraken_keeps` | the manual; the attacker's programs |
| `Twins`, `Pair`: two machines answer the same | **none** | `twin.py` |
| `Good`, `Firmware` (`level/`) | `good_there`, `round_there` | `trip.py`, `rattle/way.py` |
| `Own` (`level/`) | `demo_own`; proved for some instructions (`Known.lean`) | the manual |
| the conditions of `level/sail/First.lean` | one machine for each (`both_first` and the others) | - |

**An attacker** (another session, with its own programs; branch `keep_round1_attack5`, `sandbox/attack/`) tried the state d1e791329 in QEMU without KVM: about 40 directed probes, all 256 `int n`, 95 loads of segment registers, 3200 random or changed programs, 7 ways to end with full memory before the next program looks at it, a read error, 300 typed lines, 18 broken FAT32 volumes, 20 power cuts read back with mtools and fsck.fat. No way out of ring 3, no block changed that was not allowed, nothing leaked. The machine code is the same since then. QEMU without KVM shows nothing of caches, timing or devices.

Only suspected, not tried: an interrupt may save an instruction pointer that is no good address, and then `iretq` faults in ring 0; that would be a STOP. And as a guest of VMware: its port for guests answers ring 3 also where we forbid ports.

## Where the machine differs from the spec
* `start` is also refused if the process would be the fifth, or if its code or input is too long; `read`, `write` also if the address is not in the process's own memory.
* The disk can report an error, answer 2; one of the text output is ignored, so the text may have gaps. The spec has no such errors.
* `cpuid`, `rdrand`, `rdpid` work in ring 3 and are no requests: "the same run" means: with the same answers of these.

## Order
Next: what the third reader finds; the owner's four decisions about time. Open, and put off for now:
* `pins/` for `change.sh` and `carry.sh`: the names are there (`change.names`, `carry.names`), not yet the statements, and the two scripts do not compare. After both have passed: a line with `pins.sh change` and `pins.sh carry` at their ends, once with `PINS=new`.
* rax becomes 0 at the start of a program. rdx, r8 and r15 stay: code made by nano needs them.
* Workspaces in no partition, and the look at the start that says so ("What starts at the next boot"); then "no block of any partition ever changes" becomes a theorem. With it the attacker's scripts come into the tests.


    nano/build.sh OUT ../nano; sandbox/build.sh OUT ../nano      # OUT/sandbox.efi
    sandbox/test.py OUT ../nano 120      # in QEMU, about 2 minutes: programs that want out, every edge of every check, and lists of requests made at random; every byte of the disk is compared after each program
    sandbox/obey.py OUT ../nano          # `Obey`, record by record; needs numpy, some minutes
    sandbox/twin.py OUT ../nano          # `Twin`, the same way
    sandbox/demo.py OUT ../nano FILES    # the power cut above; FILES: `.`, after nano/build.sh, files/nano/build.sh and files/process/build.sh for OUT
    sandbox/swap.py OUT                  # another USB stick, at the prompt and while a program writes; 4 minutes
    sandbox/faults.py OUT ../nano        # planted mistakes must be noticed; 7 minutes
    pins/faults.sh LEAN WORK            # a main theorem that says less must stop the scripts; 1 minute
    code/at_faults.sh WORK ../nano      # a wrong commit of nano or Kraken must stop each script
    ./check.sh LEAN ../nano; code/ring3.sh OUT LEAN ../nano; code/sand86.sh OUT LEAN ../nano      # the proofs; the last two need Kraken, the last one half an hour the first time
