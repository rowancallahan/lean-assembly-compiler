# Small drivers written with nano (an experiment)

The part of a driver that decides something is a nano program with a theorem; the part that touches the device is C, as short as possible.
`drivers.c` includes `../uefi/boot.c` unchanged and gives it our own devices instead of the firmware's. Asked for by the owner, 2026-12-28.

    ./prove.sh                 # the theorems, in Lean, seconds
    ./prove_kraken.sh          # the theorem about whatever runs in the box; needs a clone of Kraken, see Testing/x86/README.md
    ./image.sh OUT             # nano compiles nano/*.lean; OUT/disk is the USB stick (needs x86_64-w64-mingw32-gcc)
    ./fuzz.py OUT              # the compiled programs under Linux against separate models in Python
    ./test.py OUT              # eight machines in QEMU: types, compares every pixel (needs qemu-system-x86, ovmf, mtools)
    ./faults.py OUT --vm       # planted mistakes: proof, fuzz and QEMU must each catch them
    ./check.sh OUT --all       # all of these, about six minutes, with `prove_kraken.sh`; without --all the planted mistakes are not tried in QEMU

| program | input -> output | theorem (`proofs/`) |
|---|---|---|
| `screen` | columns, rows, size of a letter, 16 colours and one behind, the font, the text with a colour for each letter, which lines -> their pixels, 4 bytes each | **the output is those lines of the picture**: the letter in cell (x / w, y / h) of the last rows of the wrapped text; a byte `a` of the font says how much of its pixel is covered; each of red, green and blue is (behind * (255 - a) + letter * a) / 255, and `behind` where there is no letter; for every font, size, colours and text |
| `keys` | state, scan codes -> characters, new state | **what comes out is what was typed**: the output is `typed`, a fold of two small functions over a table of the American keyboard (left and right shift and control, caps lock that switches once while held, E0 keys, the pause key), for every state and every sequence of bytes |
| `fat` | a path, the sectors read so far -> the sector it wants next, or the file's size and clusters, or "none" | **started again with each sector it wants, it finds the bytes of the file, or says that there is none**: `host D path (sectors + 2) [] = some (file D path)`, for every disk `D`, also a damaged one, and every path of 1 to 255 names. It never wants a sector twice and none behind the end of the disk (`step_eq`); no cluster of a file comes twice (`chain_once`) |
| `mem` | the firmware's memory map -> ranges of free pages | **exactly the free memory**: sorted ranges, none empty, a gap between any two, and a page lies in one if and only if an entry of type 7 covers it and no entry of another type does; for every map, also with overlaps and entries that run over the end |
| `boxtables` | where the areas of the box lie -> page tables, 16 KiB, or nothing | **for every 64-bit address, a walk through these tables allows exactly what the box should allow** (`box_tables`): ring 3 may read and execute the code, read the input, read and write output and work, each at its place in real memory; the supervisor's page is for ring 0 only; nothing else is there. Tables come out if and only if the places are good: aligned, and no area lies in the tables, in the supervisor's page or in another area (`box_checked`) |
| `boxend` | number, error code and registers of the trap that ended a run, the longest output -> status and length, or a reason | **finished exactly after the one call, from ring 3, with a status below 256 and a length that is allowed**; everything else is "stopped" (`box_end`, `box_limit`) |
| `boxgates` | where the task state, the supervisor's stack and its entries lie -> 7 segments, the task state, 256 gates | **ring 3 can enter through one gate only**: `int n` leads in for 128 and to one place, else nowhere (`one_gate`); no far jump, call or return leads out of ring 3 (`no_far`); no port is allowed (`no_port`); every gate leads to its own entry with interrupts off (`gates`), on the supervisor's stack (`task_state`); for all places |

`file` is the specification of FAT32, about 60 lines: sector 0, the chain of clusters in the table, a name in a directory, a path. Written from Microsoft's "FAT32 File System Specification", 1.03. Only short names (8.3).
Damaged means "none": a circle, a number that is no cluster, a file whose chain is shorter or longer than its size says, a directory of more than 4096 clusters.

![the screen](screen.png)
![1920 x 1080](screen_1080.png)

`font small`, `font medium` and `font large` change the size of the letters (cells of 8 x 18, 11 x 24, 17 x 37 pixels) and draw everything again.
Drawing takes, in QEMU without KVM at 1280 x 800, about 0.2 s for the whole screen and 0.01 to 0.02 s for one row; `drivers.c` draws only the rows that changed.

## The box: `box FILE WORDS [< FILE]`
Runs x86-64 code from the disk that nobody has proved. It is a flat binary for address 0x80000000, started as nano's code is (registers: `box.c`), so the tools compiled by nano run in it as they are; it gets the words and the file that were typed and nothing else.
It runs in ring 3 with page tables of its own: code read and execute (2 MiB), input read (2 MiB), output (16 MiB) and work (64 MiB) read and write, not executable. No ports, no system calls; its one call is `int 0x80`, "finished with status s and n bytes".
Every fault, and a timer after 3 seconds, ends the program with a message, and the command line goes on. All its memory, the general registers and the x87, SSE and AVX registers are cleared before each run. One program at a time.

![the box](box.png)

What is proved, and what is tested:
* **The bytes of the page tables, of the segments, gates and task state, and the decision about the end** (`boxtables`, `boxgates`, `boxend`, table above). The processor sets the bits "accessed" and "dirty" in the page tables; `walk` does not look at them.
* **Whatever runs in the box, for a model of the processor** (`kraken/`, `prove_kraken.sh`): Kraken's semantics (AeneasVerif/kraken @ 120924f9, not changed) of x86-64 and of AArch64, any code, every start, every value that Kraken leaves open, every number of steps:
  real memory outside output and work never changes (`box_safe`); two machines that differ only outside the four areas do the same in every step (`box_blind`), so nothing else can be read. The page tables lie as bytes in that memory, and every access is looked up in them with `translate`.
  Kraken itself lets every access pass and has one flat memory; the layer around it answers its `require_read_access`, `require_write_access` and `require_exec_access` by the page walk and stops the program if it may not do that. This works because Kraken touches memory only in `load` and `store` (x86-64 also `loadAvx`, `storeAvx`), each behind the request that belongs to it; `operation_ok` checks this for every instruction it has.
  `back_keeps` and `box_runs`: writes arrive where the tables say, and the model does run something. For AArch64 there is only this theorem, for tables of a 4 KiB granule with the same four areas (`kraken/ArmTables.lean`): no nano program that makes them, no starter, nothing that was run.
  A program that is stopped in the middle of an instruction (`rep stos`) keeps none of that instruction's writes in the model; a processor may have done some of them, in output or work. An instruction that Kraken lacks stops the program in the model.
* **Not proved, tested in QEMU:** `box.c`.

**What a reader has to believe** for the box on x86-64:
1. The processor walks page tables as `walk` in `proofs/boxtables.lean` does, and uses gates, segments and the task state as `call`, `far` and `port` in `proofs/boxgates.lean` do. Both are our own reading of the Intel manual, volume 3, not a model of a processor. `walk` leaves out the TLB: that no old entry survives rests on `box.c`, which switches global pages off.
2. Ring 3 stops privileged instructions (`cr3`, `wrmsr`, `lidt`, `hlt`, ..) and, with IOPL 0 and no list of ports, `in`, `out`, `cli` and `sti`; `syscall` and `sysenter` are off. Kraken has none of them, no faults, no interrupts and no paging.
3. The 100 instructions of assembly in `box.c`: they load these tables and no others, with the right lengths, clear the registers, enter ring 3 and come back. And its C: the places and numbers that it gives to the nano programs are true, it clears the memory, and it sets the timer.
4. Kraken's model of the instructions, for the theorem about whatever runs; that nano's compiled code does what its Lean source says is the compiler's theorem.
5. Side channels do not count: timing and caches (`rdtsc` is forbidden, that is all). Instructions that leave for a hypervisor, if there is one, and the processor's random numbers are not stopped.

SMEP, SMAP and UMIP are on if the processor has them. It must have an APIC, XSAVE and AVX, and pages that are not executable; else the machine stops at the start.

`box.s` has the programs that try to get out, with what must be on the screen: reads and writes at the edge of each area, the supervisor's page (tables, gates, stack) at its real address, the low gigabyte, the APIC, high addresses; code in the input, output and work; writing to the code and the input;
`in`, `out`, `cli`, `popf` for the ports, `hlt`, `cr3`, `wrmsr`, `lidt`, `sgdt`, `xsetbv`, `rdtsc`, `syscall`, `sysenter`, `int 32`, `int3`, a far return to ring 0, single steps, division by 0; endless loops, also without a stack; a stack that runs over; wrong lengths and status; changed rounding; a search for anything the program before left.
Each must end as written there, and the next command must work. In three places QEMU 8.2 names another reason than a real processor (`box.s` says where); the program is stopped all the same.

## Proved and not proved
* **Proved:** the programs in `nano/`, read as Lean. That nano's compiled code does the same is the compiler's theorem, with its conditions (memory, input up to 1 MiB: for `fat` 2031 sectors of tables and directories on the way to one file).
* **Not proved:** `drivers.c` and `box.c`, all of it. Finding the framebuffer (Graphics Output Protocol, UEFI 2.10, 12.9) and copying the picture; leaving the firmware (`ExitBootServices`); the keyboard controller (i8042: ports 0x60 and 0x64, polled, no interrupts);
  asking for the memory map; the PCI bus, AHCI (1.3.1) and NVMe (1.4), one command at a time; partition tables; names to 8.3; the loop around `fat` and putting the clusters together; the memory for the programs.
* **Reads only:** every disk command starts in `ata` or `nvm`, which stop the machine unless the command is READ DMA EXT, IDENTIFY, NVMe Read, Identify or "create queue". The test compares the disk's hash before and after.
* **Typing cannot stop the machine.** Scan codes wait in a buffer of 4096. If it is ever full, everything in it is forgotten, shift and control count as released and caps lock stays as it was. `test.py` tries this on a machine made slow on purpose, with room for 32.
* When something else is not as expected it stops, with white lines on the screen and the reason on the serial line.
* The list from `mem` is not used yet: it goes to the serial line, where the test compares it. How memory is given out is the owner's decision. Type 7 only: after `ExitBootServices` the memory of the boot services (types 3 and 4) is free too, but the page tables and exception handlers we still use lie there.
* **Tried in QEMU only, not on a real machine.** After `ExitBootServices` there is no USB: started from a stick, it finds files only on the laptop's own FAT32 partitions, not on the stick. For a USB stick or a USB keyboard an xHCI driver is missing.
  Not handled: the hand-over between BIOS and system of AHCI controllers that ask for it, disks behind Intel RST/VMD, disks with sectors of 4096 bytes (left out).

## Device access inside nano: what it would need
Today a nano program is a function from bytes to bytes, and `Spec` says only what the output block holds at the end. For a program that reads and writes device registers itself:
1. two primitives, read and write at a port or address, with a width;
2. a meaning for them: a run is no longer a function but a list of events, with the device's answers from outside. The headline theorem would say: the machine code makes the same events in the same order, each once;
3. the machine models must have it: uncached memory and barriers (RISC-V, ARM), `in` and `out` (x86-64);
4. memory that the device writes by itself (DMA) breaks "nobody else writes my blocks". A rule is needed for when a block belongs to the device.

Point 2 is not academic: the first version here had an `asm` without `volatile`, the C compiler moved the port read out of the loop, and the keyboard was dead.
Cheaper, and possible without a change of `Spec`: write the driver as a step function, state and last answer -> new state and next register access, as `fat` does with sectors. Then the C part is one loop that carries out accesses and knows no device.

## Gaps in nano met here
* A program cannot ask for more input while it runs, so `fat` starts from the beginning for each sector, and searches the sector it needs from the first one on (LIST_PARAM.md for the unused `x` in `p4`).
* No pairs of results with a tag: `fat` packs "found, wanted, nothing, go on" into the low bits of a number, and half of the proof is about that. `Option` or a small `inductive` as a result would remove it.
* No characters or strings, no tables: `keys` has its table as eight characters in a 64-bit number, 22 numbers behind `if`s. The proof compares them with the table of the specification.
* The font is part of the input: nano has no constant tables.
* A list in nano's compiled code holds 2 MiB (above that the program stops with status -105), less than a picture in colour (1920 x 1080 is 8.3 MB), so `screen` draws any band of lines, and is started several times.
* A loop's count must be a number in the source or the input's length, so the loops count to 256 or 65536 and leave early. One byte each for columns and rows: at most 255 x 255 letters.
* `/ 255` is slow (x86-64: through AVX), so the program multiplies and shifts; the proof says that it is the same for these numbers.
* One expression with ten operations and brackets inside brackets was refused without a reason; as two definitions it is accepted.

## What test.py runs
`commands`: an AHCI disk without partitions; files in pieces, 300 files in a directory, a full MiB, damaged files and directories. `keyboard`: every key, with an old partition table (MBR). `nvme`: an NVMe disk with a GPT; there nano compiles itself, with our screen, keyboard and disk and no firmware. `flood`: more keys than a slow machine can take. `fonts`: the three sizes at 1920 x 1080. `box0` to `box2`: the box.

## Font
`fonts/`: the letters 32 to 126 of JetBrains Mono Regular 2.304, SIL Open Font License 1.1 (`fonts/OFL.txt`), drawn by `fonts/draw.py` into grey pictures of 14, 18 and 28 pixels. The pictures are committed; the build needs neither the font nor the network.
