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

A line that is cut ends with a red `>`, and one that is moved to the left begins with a red `<`; in lists and titles, too. A picture that is cut has a red edge there. A text shows every byte: letters white, all else as the trusted screen marks it, in blue-green (`--->` a tab, `.` a space at the end of a line, `\r`, `\x1b`, `%` no newline at the end). Only whole lines are drawn.

Arrow keys come from the firmware in another way, which the base does not pass on.

## What is proved
Said in `desk/spec/Desk.lean`; read that first. No axioms but Lean's three. Each promise comes with a second theorem that shows it false for a mistake.

| | false for |
|---|---|
| **At each wait every byte of the screen is the picture of the present state**, for the bytes of the image on a model of x86-64, whatever keys and ticks come (`desk_on_x86`) | a base that waits before it has drawn; a base that throws away the time |
| No pixel lies in two panes or in none, and what a pane draws changes no pixel outside of it | panes one pixel too wide; halves that leave a gap |
| A key changes only the pane with the focus, or is one of the manager's | a manager that gives each key to all |
| The clock shows the time of the last tick; dashes, if that is no time or the clock failed | a clock one tick behind |
| A text pane shows the bytes of its file; two lines that differ look different; what is cut has a mark | a dot for each odd byte |
| A picture shows the pixels of its file, each in its place; where a part does not fit, the edge is red | rows and columns exchanged; cut without a mark |
| In the list exactly the file that Enter opens is yellow | a list that does not move with the mark |

**Assumed, not proved:** that the firmware does what the UEFI specification says of the functions that are called, and the first few instructions (`entry.S`). That a tick ever comes: if none does, the clock stands still; it shows seconds, so one can see it.
**Only tested:** that the machine code in the image is what nano's proved compiler gives, and that the files built in are as the theorems want them.
All theorems with their names, the assumptions in full, the tests and the speed: DESKTOP_BASE.md.

## Where it runs
In QEMU with the firmware OVMF; its own image. Nothing in the trusted screen or in the sandbox changes.

    desk/build.sh OUT ../nano      # OUT/desk.efi: EFI/BOOT/BOOTX64.EFI on a FAT32 stick

## Later
PNG (inflate); arrow keys; rectangles in place of whole lines; separate programs, in the sandbox.
