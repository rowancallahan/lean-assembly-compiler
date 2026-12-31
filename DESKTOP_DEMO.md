<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A tiling window manager, as a demonstration
One process that shows a few tiny programs side by side: a clock, a picture viewer, a text viewer, a list of the files. The programs are built in; the manager does not start separate ones. Only on the branch `keep_round1_desktop`. 

![five panes, from QEMU, not edited](desk/pictures/desk.png)

**Its promise is not that of the trusted screen.** There nothing is ever written over. Here everything is: *at each wait the screen shows the picture of the present state, all of it, and nothing of what was there before.* What a program showed a moment ago can be gone. Whether that is wanted is for the owner to decide; until then this is a trial in QEMU.

## The core
Two pure functions in nano's part of Lean, each a program of its own:

    step  : state, event -> state           event = a key | a clock tick with the time
    paint : state, lines a .. b -> pixels

The state: the time of the last tick, which pane has the focus, and a tree, `Tree = pane (what, position) | beside l r | below l r`. The tree is kept in bytes, node first, 4 bytes each, at most 16 panes.
**A pane is two small functions**: `key`: its position and a key to a new position, and `pixel`: a place in its rectangle to one colour. The manager alone puts pixels and alone says where a rectangle is. So a pane has no means to write elsewhere; it may return any number as a colour.
A side of a rectangle is halved, the second half gets the odd pixel. The manager draws a frame and a title in each rectangle; the frame of the pane with the focus is bright.

## Keys
| | |
|---|---|
| Tab | focus to the next pane |
| Ctrl-V, Ctrl-S | split the pane: side by side, or one below the other. The new one is the list of files. Not if a half would be under 40 pixels, or with 16 panes |
| Ctrl-W | close the pane; its neighbour gets the room. The last one becomes the list |
| Ctrl-X | swap with the next pane; the focus goes with it |
| all others | to the pane with the focus. List: `j` `k` Enter. Text: `j` `k`, space, `b`; `h` `l` to the left and right. Picture: `+` `-`. In each: `q` back to the list |

A line that is cut ends with a red `>`, and one that is moved to the left begins with a red `<`; in lists and titles, too. A text shows every byte: letters white, all else as the trusted screen marks it, in blue-green (`--->` a tab, `.` a space at the end of a line, `\r`, `\x1b`, `%` no newline at the end). Only whole lines are drawn.

Arrow keys come from the firmware in another way, which the base does not pass on.

## Where it runs
Its own image, `desk/`, with a base of its own. Nothing in the trusted screen or in the sandbox changes. The base is `start/base.lean` with a few replacements made by a script, as `nano/next/base.py` does it; `entry.S` stays as it is. A third nano program, `desk`, says in records what the base does next: run `step`, run `paint` for some lines, draw them, wait.
**New in the base: one thing, the clock.** At the start CreateEvent and SetTimer (each half second); the wait is for a key or the timer; at the timer GetTime. The time is the firmware's clock, without a time zone.
**The picture's way:** `paint` gives lines of the whole width, CopyMem puts them into the firmware's framebuffer. After a tick only the lines in which a clock has its digits, after a key all of them. That the other lines need not be drawn is a theorem (`quiet`).
**What is in the image:** two fonts of nano (JetBrains Mono), a picture as PPM (P6, 8 bits), a few texts. All of it is in the input of `paint`, so below 1 MiB in all. PNG needs inflate: later.

## Speed and memory
Measured on 2026-12-31, 100 lines of 1280 pixels, native x86-64 in a cloud machine: 15 ms for a text or a picture (20 ms in the first version), 2.5 ms for black.  Estimated from the slower figure: the whole 1280 x 800 in 0.16 s, the lines of a clock in 0.02 s; 1920 x 1080 in 0.33 s. A list in nano ends at 2^21 bytes, so the picture is made in pieces of at most 100 lines.

## Theorems
`desk/spec/Desk.lean` says what is meant; read it first. `desk/check.sh OUT ../nano` checks the proofs in `desk/proofs`, in a minute; no axioms but Lean's three. `Shown.lean` and `spec/Viewers.lean`: pictures and list. Each promise comes with a second theorem that shows it false for a mistake.

| proved | says | is false for |
|---|---|---|
| (a) `confined` | change what one pane draws, to anything: outside of its rectangle no pixel changes | panes one pixel too wide (`too_wide_is_not_confined`) |
| (b) `tiled` | after any keys: each pixel of the screen lies in exactly one rectangle, and none reaches beyond the screen | two halves of `w / 2`, or of `w / 2 + 1` (`halves_leave_a_gap`, `halves_overlap`) |
| (c) `focus_only`, `others_stay`, `managers_keys` | a key that is not the manager's changes the pane with the focus only; the manager's keys change no pane's state | a manager that gives the key to all |
| (d) `clock_shows`, `times_differ` | the pane shows `showTime t`, t the last tick; two times that are written differently look different | a clock one tick behind (`one_behind_does_not`) |
| `no_false_time` | what cannot be a time, or a clock that failed, is shown as dashes | a clock that looks at the month only |
| (e) `screen_is` | from the start on, for any keys and ticks: at each wait every line of the screen is the one of `picture state` | a machine that does not draw after a tick (`must_draw`) |
| (f) `text_shown`, `lines_honest`, `lines_plain` | a text pane draws the bytes of its file from the present line and column on; two lines that differ have different cells; a white letter is a byte of the line, all else is a mark | a dot for each odd byte, as in the first version (`dots_are_not`); marks in white (`white_marks_are_not`) |
| (g) `looks_differ` | two cells with the same pixels say the same: no mark looks like a letter | a font whose letters are all one block |
| (i) `picture_shown`, `pictures_faithful` | a picture pane draws the pixels of its file: with room for it, pixel (i, j) is a square of z by z in its place, all around is black | rows and columns exchanged (`turned_is_not`); the zoom forgotten (`unzoomed_is_not`) |
| (j) `list_shown`, `marked_is_opened` | the list draws the names of the files; with room for a line, exactly the file that Enter opens is there in yellow | a list that does not move with the mark (`unmoved_does_not`) |
| (k) `only_whole` | no half line at the bottom | the first version (`half_is_not`) |

(a) to (d) and (f) to (k) are about the specification; the marks and the proof that they are unambiguous are those of the trusted screen, taken from its files when `check.sh` runs. That the programs do it, as Lean functions: `runs_eq` (`step`), `paint_is` (`paint`), `screen_is` (all three with the records of `desk`). Down to machine code: `on_x86` (`desk/x86.sh`) for each of the three, on Kraken's model of x86-64: the code ends with the output that the Lean function says.
**The whole, on the processor:** `desk_right` says (e) of the bytes of the image on that model, with the base that runs them. **Open** is what it assumes: the firmware with its timer and its clock, `entry.S`, and two things that are only tested or joined by eye: DESKTOP_BASE.md. That the files in the image meet the conditions of the theorems is computed by `desk/test/Table.lean`, not proved.
**Not said by any theorem:** how fast the clock goes, or that it goes; what a file that is no whole picture looks like; a picture that is too large is cut without a mark.

Two more: `cut_is_marked` (`Marks.lean`): letters that do not fit are never left out without the red mark; false for the first version, whose lines just ended. `clock_keeps_lines`: a clock draws the same in all lines but its own, whatever the time, so `quiet` holds; false for one whose text reaches a line further down.

## Tests
`desk/test/fuzz.py`: random sessions, two of three nasty (screens of a few pixels, splitting until it is refused, closing the last pane, very long names, empty files): `step` in machine code against the specification, `paint` and `desk` against their Lean text. `faults.sh`: 27 planted mistakes, all noticed. `qemu.py`: random keys in QEMU, each pixel of the screen compared with the Lean text.

## How to run it
    desk/build.sh OUT ../nano                  # OUT/desk.efi: EFI/BOOT/BOOTX64.EFI on a FAT32 stick
    desk/check.sh CHK ../nano                  # the theorems
    desk/test/fuzz.py OUT CHK ../nano 300      # then desk/test/faults.sh OUT CHK ../nano
    desk/test/qemu.py OUT CHK ../nano 14 SEED
    desk/base.sh OUT2 CHK ../nano              # the base; with x86 behind it: its bytes, too
    desk/x86.sh OUT CHK ../nano                # nano's theorem for the code of the three programs; needs Kraken in ../deps/kraken

## Later
PNG (inflate); arrow keys; rectangles in place of whole lines; separate programs, in the sandbox.
