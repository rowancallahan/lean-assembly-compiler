<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What has to be believed
One list. "Tested" says by what; it does not make an assumption a theorem.

## Between the proofs and the machine
1. The loop in `start/loop.h` does what `call`, `reply` and `arounds` in `proofs/Loop.lean` say. Theorem 1 (`screen_shows`, `proofs/Drawn.lean`) is about these definitions and the Lean source of the programs, for 45 to 253 columns, at least 6 rows, a disk that is a function from path to bytes, and at least 1202 rounds for a key: after that many calls at most, the loop wants the next key. `loop.h` stops outside these sizes. Tested: `test/fuzz.py` (cells, under Linux), `test/qemu.py` (pixels, in QEMU).
2. The code does what the Lean source says. Proved for each program (`code/x86.sh`, `on_x86`): if nano's compiler for x86-64, as a Lean function, gives `code` for our text, and `code` is started as described on Kraken's model of the processor, then it ends with what our Lean function says, the one the other theorems are about. nano's proof that this compiler is correct (`C_correct_release_x86K`) is built here for it, from nano's files and Kraken's; there are no axioms but Lean's three. `code/run.sh` proves the same for any machine and any correct compiler (`code_computes`). What stays to be believed:
   - The model: Kraken's meaning of the instructions, and nano's file that makes a machine of it (`Testing/x86/Spec/X86/Kraken.lean`), with a decoder from bytes to instructions. nano's authors compared the decoder with `objdump` and a real processor; the file calls itself a proposal: nano's owner has not yet reviewed and approved it.
   - `compile text = some code`: that the bytes in the `.efi` file are what this compiler, as a Lean function, gives for the text. They are made by running nano's compiled compiler. Tested only so far: the commits 5850fd92 and cda6fcdf of nano give the same bytes for all 15 programs.
   - For `step` alone: that nano reads its text as the program of the theorem (hypothesis `text`). nano's reader has computed this, but not in the kernel, which would need more than 12 GB.
   - The conditions of nano's theorem, for every input that comes:
     - *Enough work memory.* Proved for the 14 programs without `step` (`code/Space.lean`): each needs at most 33554807 bytes, whatever the input is, if the compiler is one of nano's `compileGen` (`gen_space`). `boot.c` gives 384 MiB. The compiler for x86-64 is one of these. For `step` there is no bound yet.
     - *No list over its capacity* of 2^21 bytes. Proved for `cat`, `fat`, `dir` and `once` for every input of up to 1 MiB, and for `path` up to 128 KiB (`code/*_room.txt`): so no disk, whatever is on it, can break it there. For `cat`, sizes in the input may lie. For the other programs it is open: `step`, `pixels`, `list`, `tree` and the tools without `cat`.
     - The start is as described (`StartCorrect`, `LoaderMaps`): code, input, output and work memory in their places between 2 and 3 GiB, the registers, an address to return to. This is C and assembly (`setup`, `run`, `t0` in `start/boot.c`). Tested: `test/start.py` stops the machine in QEMU at every start and return of a program and compares registers, memory and page tables with each condition. Until 2026-12-29, without this test, it was wrong: the address to return to was outside the window and not a multiple of 4.
     - In the model nothing lies at the address to return to, and there it stops. In the machine a jump back to `boot.c` lies there.
     - The output fits: 15 MiB are free for it.

     If a program stops, for example `sort` with too many lines, the machine halts with `STOP`.
3. The C: `start/loop.h` calls the programs and hands their answers on; `start/boot.c` gives them memory, reads the sectors that they ask for, copies pixels. It draws only the rows of cells that changed, so what theorem 1 says of the pixels needs the older rows to be still there. The font in the `.efi` file is the one of the theorem: compared by `test/font.sh`. Tested in QEMU.
4. The specification says what we want. It is short so that a person can read it.

## The firmware (UEFI)
5. A key that it reports was pressed by a person. A device can pretend to be a keyboard.
6. It gives the bytes of the disk as they are, and does not write. We call only `ReadBlocks`; what the firmware does by itself we do not control. Tested: the hash of the disk is the same afterwards.
7. The memory it names as the screen is the screen, nobody else draws there, and the monitor shows it.
8. It is not hostile, and reading a hostile disk's partition table and file system did not break it. (It looks at them itself before we start.)

## The disk
9. The volumes are numbered in the order in which the firmware names them, which may change when a disk is plugged in elsewhere. A path without a number means something only if there is exactly one FAT32 volume. A volume counts if its first sector looks like FAT32; the test for this is C (`disks` in `boot.c`). More than 9 stop the machine.
10. The disk answers the same each time. Each command reads it anew.
11. `start/find.h`, C, starts `path`, then for each name of the path `dir` and `once`, which says whether the name stands there exactly once, and then `fat` or `dir` again with each sector they want. Proved for this loop as Lean defines it (`disk_shows`, `proofs/Path.lean`): what comes out is `disk` of `spec/Volumes.lean`, for up to 9 volumes with any bytes on them, also damaged ones, and paths of up to 254 bytes. With this `disk`, theorem 1 goes from the sectors to the pixels. `find` starts `tree` for one directory after the other, with what `ls` gives; proved for this loop (`find_shows`, `proofs/Tree.lean`): it writes what `spec/Find.lean` says. Which directories are left out because the work got too much is not in the specification; it is told there (`slow`), and the screen shows each of them. A sector is read once for each command and then kept. Also proved: nothing that `fat` finds is missing in what `ls` shows (`found_listed`); each entry has one line, of visible characters (`line_visible`). Tested: `test/listing.py`, `test/qemu.py` with one and two disks.
   What `ls` leaves out: what the long names of Windows are. Only the short ones, `NOTES~1.TXT`, are shown, and only they can be opened; ` long name` behind one says that Windows shows another name, and a last line counts the pieces of long names that belong to nothing. Which pieces belong to an entry is judged by their place and the sum in their byte 13, not by their numbers. Also left out: deleted entries, the disk's label. `.` and `..` appear as `\x2e` and `\x2e\x2e`; small letters, which do not belong in a short name, as `\x61`. A name with a `\` cannot be typed. Proved: a name that can be typed as `ls` shows it stands for the 11 bytes of this entry (`shown_means`), and a path with it opens the file of this entry or nothing (`shown_opens`): a name that stands twice in its directory means nothing. A disk that names a sector behind its end, or a path or directory that needs more than about 2000 sectors, stops the machine with `STOP`.

## The processor
12. It does what Kraken's model says, and has AVX. Side channels are not looked at.

## The reader
13. A person tells the bars apart (they differ in shape, not only in colour), and plain letters from dim ones, and knows that rows that have left the top of the screen are not counted anywhere.
14. They know that a line holds 200 characters: every further key does nothing, and nothing says so.
