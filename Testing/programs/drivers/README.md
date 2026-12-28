# Small drivers written with nano (an experiment)

The part of a driver that decides something is a nano program with a theorem; the part that touches the device is C, as short as possible.
`drivers.c` includes `../uefi/boot.c` unchanged and gives it our own devices instead of the firmware's. Asked for by the owner, 2026-12-28.

    ./prove.sh                 # the theorems, in Lean, seconds
    ./image.sh OUT             # nano compiles nano/*.lean; OUT/disk is the USB stick (needs x86_64-w64-mingw32-gcc)
    ./fuzz.py OUT              # the compiled programs under Linux against separate models in Python
    ./test.py OUT              # starts OUT/disk in QEMU, types, compares every pixel (needs qemu-system-x86 and ovmf)
    ./faults.py OUT --vm       # planted mistakes: proof, fuzz and QEMU must each catch them
    ./check.sh OUT             # all of these

| program | input -> output | theorem (`proofs/`) |
|---|---|---|
| `screen` | columns, rows, font, text -> a bit per pixel | **the output is the picture**: rows * 16 lines of `columns` bytes, and pixel (x, y) is bit x mod 8 (from the left) of line y mod 16 of the letter in cell (x / 8, y / 16) of the last rows of the wrapped text, background where there is none; for every font and every text |
| `keys` | state, scan codes -> characters, new state | **what comes out is what was typed**: the output is `typed`, a fold of two small functions over a table of the American keyboard (left and right shift and control, caps lock that switches once while held, E0 keys, the pause key), for every state and every sequence of bytes |

![the screen](screen.png)

## Proved and not proved
* **Proved:** the programs in `nano/`, read as Lean. That nano's compiled code does the same is the compiler's theorem, with its conditions (memory, input up to 1 MiB).
* **Not proved:** `drivers.c`: finding the framebuffer (Graphics Output Protocol, UEFI 2.10, 12.9), copying the picture there, leaving the firmware (`ExitBootServices`), the keyboard controller (i8042: ports 0x60 and 0x64, polled, no interrupts), the memory for the programs. It stops with white lines on the screen when something is not as expected.
* Tried in QEMU only, not on a real machine.

## Gaps in nano met here
* No characters or strings, no tables: `keys` has its table as eight characters in a 64-bit number, 22 numbers behind `if`s. The proof compares them with the table of the specification.
* The font is part of the input: nano has no constant tables.
* A loop's count must be a number in the source or the input's length, so `screen` counts to 4096 lines of 256 letters and leaves early. One byte each for columns and rows: at most 255 x 255 letters.

## Font
`font.txt`: the letters 32 to 126 of Spleen 8x16 2.0.2 by Frederic Cambus, BSD 2-Clause (the licence is in the file).
