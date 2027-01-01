<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The looks of the sandbox's screen
**Not yet on the screen:** `paint` is tested alone; `sys` and the base do not call it.

`paint.lean`, an ordinary program, makes the pixels of one row of cells. The system chooses each cell's kind (output, typed, prompt, status, `stopped`, reason, title, cursor), and with it the colour; a program's letters are kind 0.
Looks: `dark` (default) and `light`, Solarized by Ethan Schoonover (MIT) unchanged, and `contrast`. Fonts: `jetbrains` (default), `slab` (made from IBM Plex Mono, under another name, as its licence asks), `hack`. Cells: 10x22, 14x32, 20x44, each also twice as large. The three fonts are 431 KB.

    python3 look/test.py OUT ../nano look/pictures    # after sandbox/build.sh OUT ../nano; half a minute: every pixel against a second drawing, and the pictures

Contrast (WCAG ratio; 4.5 is the usual wish): Solarized is below it for `stopped` on dark (3.2) and for prompt (3.4) and status (3.0) on light; `contrast` is at 7.9 or more.
![dark](pictures/dark.png)
