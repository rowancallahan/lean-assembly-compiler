<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What you see is what ran

The first goal of this branch, asked for by the owner on 2026-12-28: a small machine to look for and read files on a disk (`ls`, `cat`, `grep`, `find`), where the picture on the screen can be trusted:
a line that looks like a command was typed, key by key, and the lines under it are exactly what that tool gives for these words and this disk.
**The design. Theorems 1 to 5 are proved in `proofs/`, in the form given there; what they rest on is in `ASSUMPTIONS.md`. Theorem 6 is proved in part, see the end. `ls` and `find` are done. The sections below are the plan as it was written before.**

## The model
    Event   = a key pressed
    Line    = typed (text) | output (text) | message (text) | more (hidden lines)
    session : Disk -> List Event -> List Line        -- the specification, short enough to read in one sitting
    picture : List Line -> Pixels                    -- what must be on the screen

## The theorems
1. **Shown = session.** After any keys `ks`, the pixels are `picture (session D ks)`.
   There today: `screen_picture` (pixels = picture of a coloured text), `keys_typed` (scan codes to characters), a theorem for each tool. Missing: `session` and the program that carries it out.
2. **A command line comes from keys only.** Each `typed` line in `session D ks` is `edit` of one block of consecutive keys in `ks` that ends with Enter, in order, whatever pages were shown in between (`typed_from_keys`); none comes from a file or a tool. `edit` is a fold: a character is added, Backspace removes one, Enter ends.
3. **Its output is the function's output.** The lines after `typed c` are `run (parse c) D`: the words, the bytes of the named files on `D` (`file D path`, the FAT32 specification, there today), then the tools' own functions, joined by `|`. Nothing else; `more` says how many lines and bytes of an output did not fit. Ctrl-F and Ctrl-B add another page of the last output below, with how much is before it and behind it (`page_output`), and going forward leaves nothing out but a line that is higher than a page (`page_after`). Rows that have left the screen at the top, because more was typed, are not counted anywhere.
   Two lines of output that stand next to each other on the screen do so in the output of one command line too (`neighbours`, `proofs/Lines.lean`); between others there is always a line with another bar. Theorem 1 carries this to the pixels. It says nothing of where one file ends in `cat a b`, which is one output.
4. **Two different screens of text never look the same.** `picture a = picture b -> visible a = visible b`. So a reader can go back from pixels to text without a doubt. This needs, all decidable for a fixed font:
   * different characters have different pictures, in every size, also after the colours are mixed;
   * the kinds of line differ in more than colour: a bar at the left edge that only the screen program can draw, green for `typed`, grey for `output`, red for `message`. A file that contains `# cat file.txt` then does not look like a command;
   * a line that is broken at the edge is marked, and so is a space at the end of a line.
5. **Nothing on the screen is ever written over.** `session D ks` is a prefix of `session D (ks ++ more)`: lines are only added below, and old ones move up. The one exception is the line that is being typed, where Backspace works until Enter.
   No byte is a command to the screen: carriage return, backspace, escape sequences (colours, moving the cursor, clearing) are shown with their marks and do nothing. So no progress bars that redraw themselves, on purpose.
   The same goes for Unicode's ways to mislead (text that runs from right to left, characters without width, letters that look like others): their bytes are shown.
6. **The compiled code does it.** nano's theorem carries 1 to 5 from the Lean source to the x86-64 code, on Kraken.

## What is wrong today (measured on the fonts at 5850fd92)
* The 94 visible characters all differ, in all three sizes. The nearest pair is `h` and `n`.
* **160 other bytes look exactly like a full stop** (0 to 31 without the newline, 127 to 255): the C starter turns each into `.` before it is drawn (`ch` in `uefi/boot.c`), so tabs, control characters and real full stops cannot be told apart. In the font itself they are empty, like a space. They need the visible forms below.
* No file can write over the screen today, for the same reason; but that rests on one line of unproved C. The screen driver behind it (`put` in `drivers.c`) does obey a backspace and drops a carriage return. In the new program neither exists.
* `typed` and `output` differ only in the shade: white and light grey. Too close to rely on.
* A long line that is broken looks like two lines.

## Every byte has its own look (no exceptions, so that theorem 4 has none)
| byte | on the screen |
|---|---|
| space | empty; at the end of a line a dim dot |
| newline | a new line; a missing one at the end of the file is marked |
| tab | a dim arrow, then empty up to the next multiple of 8, in cells that are not space (a dim line) |
| carriage return | a dim `\r`: files from Windows have one in each line, and on a usual terminal it can hide text |
| 0 to 31, 127 | dim `\x1b` and so on |
| 128 to 255 | dim `\xc3` and so on; letters such as é later, only those whose picture differs from all others |

"Dim" is a colour that only the screen program gives, so a file that contains the four characters `\x1b` looks different.
**The one carve-out, if the owner wants it (default: off):** white space. Tabs are drawn as plain spaces and spaces at the end of a line are not marked. Theorem 4 then says
`picture a = picture b -> squash (visible a) = squash (visible b)`, where `squash` turns each tab into the spaces it is drawn as and drops the spaces at the end of a line. Nothing else is ever left out: a carriage return, control characters and bytes from 128 up stay marked.

Later, if the marks are in the way: a command `plain` that hides them, with a bar of another colour as long as it is on. Theorem 4 then holds only without `plain`.

## What stays an assumption, to be written on one page
* The keys: that a scan code means that a person pressed that key (a USB device can pretend), and, with the firmware's drivers, that the firmware passes keys and disk bytes on as they are and shows the pixels that it is given.
* The graphics hardware and the monitor show the memory they are given; the processor does what Kraken says.
* "The disk" is what the disk answers. That a file is genuine is another question; a list of SHA-256 sums could answer it later.
* `entry.S`, the 26 instructions of assembly between the firmware and the machine code from Lean (`ENTRY.md`).

## Order
1. `session`, `edit`, `parse`, `run` as Lean definitions; theorems 2 and 3 about them.
2. The new screen program: bars, visible forms, marks for broken lines; theorem 4, for the three fonts.
3. The nano program for one step (state, key or file bytes -> new state, what to draw or which file to read) and theorem 1. It has the form of `fat`: called again with each answer, so it needs no memory between calls inside nano.
4. `ls` and `find`: a directory as text, on the same FAT32 specification.
5. A test in QEMU: random keys and random disks, also with files made to look like commands; the picture is read back to text and compared with `session`.
6. Then the C, piece by piece. Done: there is none left but in the tests.

## Theorem 6, how far it is
`code/run.sh` applies nano's proof tool (`Testing/trialexport`, at nano's commit cdec48c6) to the text of each program, `code/x86.sh` joins the result with nano's theorem about its compiler for x86-64 on Kraken's model. Proved for all 42 programs in the image, `on_x86`:

> If nano's compiler for x86-64 gives `code` for this text, and `code` is started as described with enough memory, it ends with exactly what our Lean function gives for the input.

Missing:
1. That the bytes in the `.efi` file are this `code`, as a theorem. For a text above about 1000 bytes the kernel cannot run the compiler. `ASSUMPTIONS.md` says how it was tested.
2. Capacity: that no list gets longer than 2^21 bytes is proved for all 42 programs in the image, for the tools (not `cat`, `echo`, `cmp`, `du`, `head`, `tail`, `wc`, `sha256sum`), `step` and `pixels` under the condition that the output does not (and `sort` has at most 100000 lines). `step` and `pixels` meet it in every session (`never_too_long`, `show_ok`); for the tools `ASSUMPTIONS.md` says what happens if they do not.
3. That the code is started as described. For `start/base.lean` it is proved from its bytes (`called`, `code/Calls86.lean`), and with it the whole way from the first instruction to the screen: `trusted_screen`, `code/Image.lean`; and that the machine does not stop by itself, but comes to the next wait for a key after each one: `goes_on`, there. What is left there is assembly of about 120 lines and the firmware: `ASSUMPTIONS.md`.
