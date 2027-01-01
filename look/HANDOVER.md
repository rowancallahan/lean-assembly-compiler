<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The screen: what is there, and what `sys` has to do (for SANDBOX)
**Base, done** (`sandbox/base.lean`, tested by `look/box_test.py`): at W + 0x1307800 width, height in pixels (4 bytes each; 0: no screen, keep today's way and send no record 17); at W + 0x1380000 the letters, 147060 bytes: 10x22 at +0, 14x32 at +20900, 20x44 at +63460; `paint` is program 6. These two places must stay through `clean`.

**Record 17**, `a b c`: size `c` = w | h<<16 to place `b` = x | y<<16. `a < 2^31`: from W + a, w*h pixels of 4 bytes. Else from the screen, `a` = x | y<<16 | 2^31, **only upwards** (source y greater than b's y; OVMF's `Blt` loses a line else). The base stops the machine if: no screen, w or h 0, out of the screen, memory source past the end, a screen source not below the place.

**`paint`**, run as `run x 6 n` on n bytes at 0; its pixels are at 0x200000:

| byte | a row of cells (mode 0) | a plain rectangle (mode 1) |
|---|---|---|
| 0-1 | cells, high byte first | unused |
| 2, 3 | cell width, height | unused |
| 4 | scale, 1 or 2 | unused |
| 5 | look: 0 dark, 1 light, 2 contrast | the same |
| 6 | 0 | 1 |
| 7.. | letters of that size (95*w*h bytes), then cells: letter, kind | width (2 bytes), height (2), kind (1); at most 524288 pixels |

Kinds: 0 output, 1 typed, 2 `$ `, 3 `status`, 4 `stopped`, 5 the reason behind them, 6 title line, 7 cursor. Only `sys` chooses them; what a program prints is kind 0. A letter outside 32 to 126 or a wrong length gives no output at all: take the rectangle from your own numbers, never from `paint`'s.

**Order, for `sys`:**
1. At the start, if there is a screen: fill it with mode 1 in strips, title line (kind 6). After the first record 17 the base sends record 8 to the serial line only: from then on `sys` draws everything that it prints, and still emits record 8 for the serial line.
2. For each row that changed: `cp` header, letters and cells to 0; `run 6`; record 17 from 0x200000. Only rows that will still be visible after this print (a row takes 45 ms at 3840 wide under QEMU).
3. No room below: record 17 from the screen, up by a third of the text area; then fill what became free.
4. Before the prompt: scroll so that the prompt stands at one fixed row; set the cursor cell back.
5. `look dark|light|contrast [normal|large|huge]`: one cell that survives `clean` (one line in `Stays`); then redraw from step 1. Double size on a screen of 3200 or wider.

`STOP` messages still go to the firmware's own output, over the picture.
