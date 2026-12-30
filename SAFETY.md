<!-- SPDX-License-Identifier: GPL-2.0-only -->
# For looking at files that may be hostile

The purpose, from the owner (2026-12-28): start a computer from this stick, look at files and disks from anywhere, and stay safe; with proofs where others have promises.
**Not ready for use: part of it is a design, much of it is not proved down to the machine code, it has run in QEMU only, and nobody outside has reviewed it. No text for users may say more than the table below does.**

## Who attacks, and with what
The attacker chooses every byte of a file, every file name, and every byte of the file system (sizes, chains, partition tables). They know this program and its source. They do not control the firmware, the processor or this stick.

| promise | how | today |
|---|---|---|
| A file cannot run | fixed rule: nothing read from the disk is ever executed, also not as a script; what runs was typed; `try`, `box` and `nano` are left out of this version | to build |
| A file cannot break a tool | the tools' theorems hold for every input; nano's theorem carries them to the machine code (memory, sizes: its conditions) | proved for the Lean programs, and for nano's code on a model of x86-64 with the hypotheses in `ASSUMPTIONS.md`, 2 |
| A damaged or hostile file system cannot break the reader | `fat`: for every disk, also a damaged one, it gives the file or "none", ends, and asks for no sector behind the end | proved for the Lean programs, with `drive` that reads the sectors for them |
| A disk or file cannot stop the machine, or keep another disk from being read | what is wrong with a disk makes only its own files impossible to open; the list of the volumes says why | which disks are not opened: proved for the Lean program. That nothing halts: tested, see below. **Not kept in one case:** a disk with 254 or more volumes can take all the numbers |
| A file cannot lie on the screen | `TRUSTED_SCREEN.md`: no fake commands, nothing written over, every byte has its own look, hidden lines are counted | proved for the Lean programs (`screen_shows`, theorems 2 to 5); tested with hostile files, see below |
| A file name cannot lie | names go through the same screen; one line for each entry; a name that can be typed as it is shown opens exactly the entry that was shown, or nothing (`shown_opens`) | proved for the Lean programs |
| The disk is not changed | only commands that read exist | **proved** for the bytes of the base and the programs on the model of x86-64 (`never_written`, `code/Image.lean`): at each step, whatever is typed and whatever is on the disks, the machine either executes an instruction of ours, which can only touch our own memory, or calls the firmware for one of nine things, of which the only one for a disk is ReadBlocks. Assumed: that the entry which UEFI calls ReadBlocks is a function that does not write, and what the firmware does by itself (`ASSUMPTIONS.md`). Tested: `test/gate.py` stops at each call of the firmware; the disk's hash is the same afterwards |
| Nothing is sent, nothing stays | no network, no writing; each start is fresh; memory is cleared between runs | no network code; clearing in the box only |
| Second wall | each tool runs in the box (ring 3, own page tables), so that a mistake below the proofs still stays inside | the box works in QEMU; the tools do not run in it by default |

## What the screen does not protect from
Looked for on purpose, as somebody who knows this program and wants the reader to believe something false.

**A text that imitates a prompt.** A file may contain `cat ok.txt` and, below it, `all is well`. The letters are then the same as those of a real command. The theorem does not forbid this; it says that the row looks different *at one place*: the bar at the left edge. Typed: broad and green. From a tool: thin and grey. The program's own messages: red, in short pieces. "More lines": yellow, in long pieces. A file cannot draw in this column, and neither a long line nor any byte gets out of its own row. **So the rule for the reader is: look at the bar, not at the words.** Who reads only the words can be deceived; no test here says how often people do.

What can still mislead, all of it known and none of it hidden by the screen:
1. **Two entries with the same name.** `ls` shows both and does not mark them. Neither can be opened: `not there, there twice, damaged or slow`. A disk that was written properly has none.
2. **The top of the screen.** The answer to the last command is there from its first row, or a yellow line says how much is missing; another page of it begins with a yellow line that says how much is before it. The command itself has left the screen then. Older rows leave at the top one by one: what stands there may be the middle of a line, or belong to a command that is no longer visible.
3. **`cat a b`** puts the files directly behind each other. If `a` does not end with a newline, the first line of `b` goes on in the last line of `a`; nothing shows where one ends. One file at a time is safe.
4. **Letters that look alike**, `0` and `O`, `1` and `l`. Letters of other alphabets do not: they are shown as `\xd0\xb0`.
5. **Only FAT32 is seen.** Other partitions, a disk's free space, what is behind the end of a file in its last cluster, and deleted files are not shown, and nothing says that they are there.
6. **`find` may stop early**, and always says so: a directory that it did not look into has a line, and `stopped here` stands at the end if there are more than 500000 bytes or 1000 directories. `.` and `..` are never looked into.
   **A mark in a typed name**, `cat M\x9aLLER.TXT`, is four letters on the screen, and stays so. It becomes a byte only in `Volumes.name`, where the name is compared with those on the disk; `Session.lean`, which says what is on the screen, does not know marks. So a typed `\x08` cannot take back a letter, and a typed `\x2f` cuts no path. A `\` that begins no mark of `ls`, also `\x41` or `\x9A`, is refused with the message for a file that is not there.
7. **Dates and attributes** (hidden, system) are not shown.
   **A long name is a claim of the disk:** `88 PHOTO~1.EXE long 'photo.jpg'`. It opens nothing, and it can be the name of another file: `9 EVIL.TXT long 'OK.TXT'`. The name to type is the one without quotes. Letters that are not ASCII are marks, `\u00fc`. Two entries may have the same long name; nothing says so. `find | grep OK.TXT` also gives lines in which only the long name has it.
8. **A disk can cost time.** Each path gets about 10 seconds of work, `find` behind its first directory about 4 more; then it says `slow`, or that a directory was not looked into (`test/slow.py`). These are estimates made under Linux. A disk that answers slowly, or whose errors take the firmware long, costs more. The screen shows nothing meanwhile.
   One message stands for all reasons: `not there, there twice, damaged or slow`. Which one it is, is not said.
9. **Messages stop at the first error:** in `cat a nix` only `nix` is reported, `a` is not shown.

**Tested with hostile input.** `test/fuzz.py`: two of three sessions are hostile (false sessions, false rows made with lines of exactly the screen's width, escape sequences, carriage returns and backspaces, bidirectional and invisible characters, broken UTF-8, all 256 bytes, lines of 60000 bytes, text hidden far to the right or behind what is shown, keys of all values, lines that are too long, 50 commands in a line). Besides the comparison with the specification, `test/reader.py`, written without it, gets only the cells of a picture and says what was typed and what the file contains; it must be right each time. `test/listing.py`: every disk is damaged, two of three by somebody who knows FAT32 (loops in the table, directories that contain themselves, sizes that lie, files that share clusters, names made to be taken for others).

This way of looking found four mistakes on 2026-12-29, all repaired: `ls` showed a name in small letters, and `cat` with this name opened another file; a mark such as `\x2e` could be typed as a name, and opened a file with this name; an empty directory stopped the machine; and a directory whose clusters form a loop filled a list of the program, which stopped the machine too. The last one was no contradiction to the theorem: the theorem has the condition that no list overflows, and nobody had asked whether a disk can break it. `dir` now walks to the end once before it writes, and for `fat`, `path`, `dir`, `once` and `cat` it is proved that no disk can do this. Since 2026-12-30 it is answered for the others too, see the list below.

**What could halt the machine, until 2026-12-29.** Looked for after the owner's rule that a hostile disk may make itself unreadable, never the machine: a disk that claims more sectors than it has; a sector that cannot be read; a directory of more than 2000 sectors; more than nine volumes; a file with more than 111430 lines, given to `sort`, which needs no attacker at all; `grep -n` with a very long answer. The third was known to our own test, which counted it as allowed. Now each has its message, `test/listing.py` allows no halt, and `test/evil.py` tries bad disks in QEMU. Also found: `cat` of a file of 300 MB ran for more than two minutes.

**Every reason to stop**, read from `entry.S`, `base.lean` and `drive.lean`. A stop is a word on the screen and nothing more; no input is lost but the session.

*At the start, before anything can be typed.* These depend on the machine, not on what a disk holds:
- `STOP: start` (`prep` in `base.lean`): no AVX or XSAVE, page tables of five levels, PCID, CET, encrypted memory, or not 514 MiB of memory at one place below 2 GiB. Tested each (`test/entry.py`); five levels, CET and encrypted memory only by changing the number that was read from the processor.
- `STOP` (`base.lean`): the firmware knows no disk at all, or more than 4000; it has no screen, or says a mistake when asked for them; a line of the screen has more than 65536 bytes, or the screen more than 65536 lines.
- `STOP` (`drive`): the pixels are of a kind that we do not know; fewer than 45 columns or 16 rows. No screen is too big for the rows: only as many are used as have room in 60000 bytes, and below them it stays black (`Screen.rowsOf`, `spec/Session.lean`). With the small font and 3840 x 2160 points these are 117 of 120. Until 2026-12-30 such a screen ended here.

*Afterwards, by our own programs:*

| reason | can it happen? |
|---|---|
| `drive` gives up | **no, for any input** (`drive_fits`): it writes at most 67312 bytes |
| `swap` gives up | **no, for any input** (`swap_fits`) |
| `step` gives up, or its next input would be over 1 MiB | **no, for all disks and all keys** (`never_too_long`, `proofs/Shown.lean`; `step_fits`), in the loop of theorem 1 |
| `step` wants something that `drive` refuses: more than 900000 bytes, a path over 254, a tool without a number, a tool's input over 1 MiB | **no**, by the same theorem |
| `pixels` gives up | **no**: `drive` asks for at most 1 MiB of pixels at a time (`show_ok`, `proofs/Paint.lean`; `pixels_fits`) |
| one row of letters needs more than 1 MiB of pixels | **no**, by `goes_on`; with our three fonts it is at most 255 cells of 17 x 37 points, 641580 bytes |
| `list` or `tree` gives up | **no, for all disks** (`Entries.Long.m_len` and `Tree.Long.m_len`, `proofs/Lengths.lean`; `finding_ends`, `proofs/Below.lean`); it would not stop the machine |
| `fat`, `dir`, `path` or `once` gives up | **no, for all disks** (`fat'` and so on in `Ours`, proved in `code/x86.sh`); it would not stop the machine |
| a tool gives up | yes, when its output is too long or `sort` gets too many lines. That does not stop the machine: a message |
| a record of `drive` is out of bounds, or `drive` meets something that it does not expect | **no, for all disks and all keys** (`goes_on`). That the base would stop is tested with records made by hand (`test/stops.py`) |

**It goes on** (`goes_on`, `code/Image.lean`, for the bytes of the base on the model of x86-64; `always_waits`, `proofs/Whole.lean`, for the records). If none of the reasons above that belong to the start is there, then the machine reaches the first wait for a key, and after each key the next one, for the first 2^44 keys, whatever is on the disks and whatever is typed. So it neither stops nor runs in a circle for ever. Conditions:
- the base starts as described (`Assumed`), so `entry.S` and `prep` with their `STOP: start` are before this theorem;
- the firmware answers the three questions of the start without an error, and knows 1 to 4000 disks; the screen is one that `drive` takes (`Able`, `Suits`);
- each call of the firmware comes back, with an answer that its contract allows.

Not in it: how long it takes from one key to the next. The number of steps is finite, no more is proved; the bound for the work of one path is `drive`'s own estimate (item 11 of `ASSUMPTIONS.md`), and the time was only measured (`test/slow.py`).

*Because of the firmware:* a call that never comes back, a fault inside it, or an interrupt that cannot be turned off. We cannot exclude these. A mistake that it reports when a sector or a key is read does not stop us: the path is not there, or there was no key.

## The weak place: the firmware
Firmware reads partition tables and FAT itself, with unproved C, and its mistakes there are attacks from a hostile disk. Therefore:
1. Do not use the firmware's *file* interface for the disk that is looked at. Ask it only for raw sectors, and let our proved `fat` do the reading.
2. That does not stop the firmware from looking at a disk by itself when it is plugged in or at the start. Advice for users: start first, plug in later. It lowers the risk, no more.
3. With our own drivers the firmware is out of the way after the start. This is the reason to write them, USB above all.

## Not covered, to be said openly
* A device that is no disk but claims to be a keyboard, or attacks the USB controller or the memory (DMA). An IOMMU set up by us would help with the last; later.
* A firmware that is already hostile; mistakes of the processor; side channels.
* What a person does after reading: a true picture of a false text is still a false text.
* Formats: PDF, Word, pictures are shown as bytes and text, not drawn. That is the point: a drawing program is where most of the attacks land.

## Before anybody relies on it
The table all "proved" or marked as an assumption; the C gone (done); the page of assumptions; tests with hostile files and file systems (done under Linux and in QEMU, see above; known attacks on other readers not yet collected); a real machine; a review by somebody who did not write it.
