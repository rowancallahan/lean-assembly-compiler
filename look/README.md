<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The looks of the sandbox's screen
**Not yet on the screen:** the base can do it, `sys` does not ask yet.

For `sys`: at W + 0x1307800 width and height of the screen (two of 4 bytes; 0: none); at W + 0x1380000 the letters (jetbrains, slab, hack; in each 10x22, 14x32, 20x44; 441180 bytes); `paint` is program 6. Record 17, `a b c`: to the place b (x | y<<16) a rectangle of size c (w | h<<16); from memory at a (4 bytes a pixel, blue first) if a < 2^31, else from the screen at x | y<<16 | 2^31, only upwards. After the first record 17 what is printed goes to the serial line only.
`python3 look/box_test.py ../nano` (a minute, QEMU): all this, with a copy of `sys` that asks. Found there: OVMF's `Blt` loses the first line of a copy from the screen to the screen that goes down or sideways; upwards it is right. Under QEMU without KVM at 3840 x 2160: a line 48 ms, a scroll of two thirds 6 ms; no real machine yet.

`paint.lean`, an ordinary program, makes the pixels of one row of cells. The system chooses each cell's kind (output, typed, prompt, status, `stopped`, reason, title, cursor), and with it the colour; a program's letters are kind 0.
Looks: `dark` (default) and `light`, Solarized by Ethan Schoonover (MIT) unchanged, and `contrast`. Fonts: `jetbrains` (default), `slab` (made from IBM Plex Mono, under another name, as its licence asks), `hack`. Cells: 10x22, 14x32, 20x44, each also twice as large. The three fonts are 431 KB.

    python3 look/test.py OUT ../nano look/pictures    # after sandbox/build.sh OUT ../nano; half a minute: every pixel against a second drawing, and the pictures

Contrast (WCAG ratio; 4.5 is the usual wish): Solarized is below it for `stopped` on dark (3.2) and for prompt (3.4) and status (3.0) on light; `contrast` is at 7.9 or more.
![dark](pictures/dark.png)
