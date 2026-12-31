<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A tiling window manager, as a demonstration
One process that shows a few tiny programs side by side: a clock, a picture viewer, a text viewer, a list of the files. The programs are built in; the manager does not start separate ones. Only on the branch `keep_round1_desktop`. **This is the plan, written before the code; what is done stands at the end.**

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
| all others | to the pane with the focus. List: `j` `k` Enter. Text: `j` `k`, space, `b`. Picture: `+` `-`. In each: `q` back to the list |

Arrow keys come from the firmware in another way, which the base does not pass on.

## Where it runs
Its own image, `desk/`, with a base of its own. Nothing in the trusted screen or in the sandbox changes. The base is `start/base.lean` with a few replacements made by a script, as `nano/next/base.py` does it; `entry.S` stays as it is. A third nano program, `desk`, says in records what the base does next: run `step`, run `paint` for some lines, draw them, wait.
**New in the base: one thing, the clock.** At the start CreateEvent and SetTimer (each half second); the wait is for a key or the timer; at the timer GetTime. The time is the firmware's clock, without a time zone.
**The picture's way:** `paint` gives lines of the whole width, CopyMem puts them into the firmware's framebuffer. After a tick only the lines in which a clock has its digits, after a key all of them. That the other lines need not be drawn is a theorem to prove (`quiet`).
**What is in the image:** two fonts of nano (JetBrains Mono), a picture as PPM (P6, 8 bits), a few texts. All of it is in the input of `paint`, so below 1 MiB in all. PNG needs inflate: later.

## Speed and memory
Measured on 2026-12-31 with a first version of `paint`, 100 lines of 1280 pixels, native x86-64 in a cloud machine: 20 ms for letters, a picture or the clock, 2.5 ms for black. The same under `qemu-x86_64`, which imitates each instruction: 60 ms and 14 ms. Estimated from that: the whole 1280 x 800 in 0.16 s, the lines of a clock in 0.02 s; 1920 x 1080 in 0.33 s. A list in nano ends at 2^21 bytes, so the picture is made in pieces of at most 100 lines.

## Theorems
About the functions that nano compiles. Each comes with a second one: a manager with a planted mistake, for which the statement is false.

| | says | is false for |
|---|---|---|
| (a) `confined` | change what one pane's `pixel` returns, to anything: outside of its rectangle no pixel changes | a manager that draws a pane one pixel too wide |
| (b) `tiled` | after any keys: each pixel of the screen lies in exactly one rectangle, and none reaches beyond the screen | two halves of `w / 2` with an odd `w`; `w / 2 + 1` twice |
| (c) `focus_only` | a key that is not the manager's changes the pane with the focus and no other; the manager's keys change no pane's state (closing removes one) | a manager that gives the key to all |
| (d) `clock_shows` | the letters in the clock pane are `showTime t`, t the last tick; two times that differ look different | a clock that shows the tick before |
| (e) `screen_is` | whenever the machine waits, the screen is `picture state` | leaving out lines after a tick in which a clock has its digits |

(a) to (d) are about `step` and `paint`. (e) is about the records of `desk` and `obey` (`proofs/Base.lean`), the description of the base. nano's theorem then carries `step`, `paint` and `desk` to x86-64 on Kraken's model, as `code/x86.sh` does for the tools.
**Not proved in the first version:** that the changed base in machine code does what `obey` says (proved for the base it is made from); the firmware, its clock and its timer; that the letters in the viewers are the right ones.

## Tests
`desk/test`: random keys, two thirds nasty (screens of a few pixels, splitting until it is refused, closing the last pane, names of thousands of letters, empty files), the machine code against the Lean functions; and in QEMU: keys in, the picture read back and compared.

## Order
`step` and `paint`; tests; the base; pictures from QEMU; the theorems (b), (c), (a), (d), (e); x86-64.
