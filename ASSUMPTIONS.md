<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What has to be believed
One list. "Tested" says by what; it does not make an assumption a theorem.

## Between the proofs and the machine
1. The loop in `start/loop.h` does what `call`, `reply` and `arounds` in `proofs/Loop.lean` say. Theorem 1 (`screen_shows`, `proofs/Drawn.lean`) is about these definitions and the Lean source of the programs, for 45 to 253 columns, at least 6 rows, a disk that is a function from path to bytes, and "enough rounds": the loop reaches the next key after finitely many calls, no bound is stated. `loop.h` stops outside these sizes. Tested: `test/fuzz.py` (cells, under Linux), `test/qemu.py` (pixels, in QEMU).
2. nano's compiled code does what the Lean source says. This is nano's theorem for x86-64, with its conditions: enough memory, input up to 1 MiB, no list over its capacity. It is not joined here with our theorems. If a program stops, for example `sort` with too many lines, the machine halts with `STOP`.
3. The C: `start/loop.h` calls the programs and hands their answers on; `start/boot.c` gives them memory, turns a path into 8.3 names, reads the sectors that `fat` names, copies pixels. It draws only the rows of cells that changed, so what theorem 1 says of the pixels needs the older rows to be still there. The font in the `.efi` file is the one of the theorem: compared by `test/font.sh`. Tested in QEMU.
4. The specification says what we want. It is short so that a person can read it.

## The firmware (UEFI)
5. A key that it reports was pressed by a person. A device can pretend to be a keyboard.
6. It gives the bytes of the disk as they are, and does not write. We call only `ReadBlocks`; what the firmware does by itself we do not control. Tested: the hash of the disk is the same afterwards.
7. The memory it names as the screen is the screen, nobody else draws there, and the monitor shows it.
8. It is not hostile, and reading a hostile disk's partition table and file system did not break it. (It looks at them itself before we start.)

## The disk
9. "The file with this path" is the one that `fat` finds on the **first** FAT32 volume, in the firmware's order, that has it. With two disks this may be another disk than the one you think of; the screen does not say which.
10. The disk answers the same each time. Each command reads it anew.
11. The connection of the theorems of `fat` and `dir` with the `Disk` of the specification is `start/find.h`, which is C: it turns a path into names of 8 + 3 letters, and starts the program again with each sector it wants. Proved: started again like this, `dir` gives `listing` (`spec/Listing.lean`) on every disk, also a damaged one (`dir_shows`); nothing that `fat` finds is missing in it (`found_listed`); each entry has one line, of visible characters (`line_visible`). Tested: `test/listing.py`.
   What `ls` leaves out: the long names of Windows (only the short ones, `NOTES~1.TXT`, are shown, and only they can be opened), deleted entries, the disk's label. `.` and `..` appear as `\x2e` and `\x2e\x2e`. A disk that names a sector behind its end, or a path or directory that needs more than about 2000 sectors, stops the machine with `STOP`.

## The processor
12. It does what Kraken's model says, and has AVX. Side channels are not looked at.

## The reader
13. A person tells the bars apart (they differ in shape, not only in colour), and plain letters from dim ones, and knows that rows that have left the top of the screen are not counted anywhere.
