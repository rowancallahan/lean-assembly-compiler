# The screen (step 2 of KEYS.md): what would be built, and the words that change

## Chosen on 1 January: way C, our own letters
The base writes the pixels itself into the memory of the screen that the firmware names at the start. An **unproved trial** is in `level/pixels_trial.patch`, on top of `share:`; pictures of it: [the prompt](pictures/prompt.png), [a program with `keys: screen:`](pictures/screen.png). What it does:
* Each pair of colours has a sheet of 95 letters (JetBrains Mono, 10 x 22, colours from Solarized), made once by a program of nano. The 8 of the system are made at the start, one for a program when it is first used in a command. 136 sheets fit, 11 MB, so none is ever thrown away.
* One new record, 17, without arguments: the base draws the rows that changed, from a table of letters in the memory of `sys`, with 5 moves of 8 bytes for each line of a letter. About 60 instructions. No call to the firmware; CopyMem is not used either.
* The memory of the screen gets its own place in the page tables of the base, behind our window, because its real address may lie where our window is. Ring 3 has other tables and does not see it.
* Checked at the start: the kind of pixels (red or blue first, 4 bytes), that lines and rows fit into the size that the firmware gives. **Not yet checked:** that the range does not touch ordinary memory. Without such a screen it says STOP.

Measured in QEMU without KVM, while other long runs took the processors:

| | |
|---|---|
| a picture of 23 x 80 letters, with the 23 requests for it | 5.4 ms (the firmware's letters: 15 to 24 ms) |
| moving the cursor | 0.17 ms |
| the first letter in a new pair of colours (its sheet is made) | 4.6 ms |
| the same picture drawn anew each time, without sheets | about 85 ms, calculated from the line above |

In the trial only: what is printed goes to the serial line through the firmware as well, for our tests. That is one more function of the firmware and must go before the proofs.

The plan below is the older one, with the firmware's letters. Its points 1, 4, 5 and 6 stay; 2 and 3, the cursor and the line ends, are no longer needed.

Nothing of this is built, proved or approved. First the measurement, then the choices, then the words.

**Measured** in QEMU without KVM, with the firmware's own text functions (a small C program, not part of the system; two runs each, 160 x 42 and 100 x 31 letters):

| | ms |
|---|---|
| a full picture, 23 rows of 80 letters, one call for each row | 15 to 24 |
| one row of 80 letters | 0.7 |
| moving the cursor | below 0.02 |
| clearing by the firmware's ClearScreen | 1 to 2 |
| one line end in the last row, which moves the whole picture up | 0.5 to 1.3 |

So the firmware is fast enough here, and MUSL's `paint` is not needed. Not measured: a real machine; its firmware may be much slower with a large screen.

## Choices
1. **The rectangle is always 23 rows of 80 letters**: rows 1 to 23 of the screen, all columns from 0 to 79. UEFI says that every firmware has 80 x 25. So we need not ask how large the screen is, and nothing new is believed about that. On a larger screen the rest stays empty. A program asks for the size with request 7 and no letters, so a larger rectangle later needs no new programs.
2. **One new record, 18**: the cursor to column a, row b. The firmware's SetCursorPosition. The letters go through record 8, as today.
3. **Clearing needs no new call**: 256 line ends, printed with record 8, move everything out of the picture, at the start and at the end of a command with `screen:`. About 0.3 s each time; afterwards the prompt stands in the last row. (ClearScreen would be faster, but it is one more function of the firmware of which something must be believed.)
4. Typed order: `keys: share: screen: r:.. w:..`. In a START the word may be 0 to 7, 4 is `screen:`; with `share:` and only if the parent has it.
5. Request 3 (print) is refused with -13 in the whole command if `screen:` was typed, for children, too.

6. **The system's row (row 0) says who gets the keys**, and no program can draw there. Left the line as it was typed, cut off after 50 letters; right one of: `keys: the program`, `keys: a program it started (1)`, `(2)`, `(3)`, `keys: nobody waits`. The number is how deep it is. It changes before the answer to a wait, when another process waits than last time; that is one cursor and one text more, below 1 ms.
   * *It cannot name the child.* A program starts bytes from its memory, not a file; the system never sees a name. A name that the parent hands over would be the parent's word only, and a hostile parent would say "shell". So the row says what the system knows: that it is not the program that was typed.
   * *Only with `screen:`.* Without it there is no row that is the system's: text moves up, and a program can print a line that looks like ours. So for a password: `keys: screen:`.
   * To be tested, not proved: that what one sees there is what was ordered. To be proved: that the text is ordered before a wait of another process is answered, and that nothing else is ever ordered for row 0.

## Words of what is believed of the firmware (`Reply`, proofs/Disks.lean); `old` is empty
```
new:  /-- SetCursorPosition: the cursor of the text -/
new:  place : c.reg 0 = F.place → c.reg 1 = F.text → (d' = d) ∧ (c'.mem = c.mem)
```
In plain words: **if we tell the firmware where to put the cursor, it writes to no disk and not into our memory.** The same is assumed today for its text and its colour (`say`, `colour`).

What `sys` may ask for (`Asks`; this is proved, not believed), so the cursor is never set elsewhere, in no run:
```
new:  | place : c.reg 0 = F.place → c.reg 1 = F.text → c.reg 2 < 80 → c.reg 8 < 24 → Asks R W c
```

## Words of the rules (spec/Sandbox.lean): only a comment
```
old:  rows : Nat      -- the rectangle: the whole screen but two rows, the system's first one and the last one
new:  rows : Nat      -- the rectangle: 23 rows of 80 letters, below the system's row at the top; the last row is never used
```

## What the promises would say of request 7
* With `screen:`, a row below 23, no letter beyond column 79, and only letters from 32 to 126: the answer is 0, and in this round `sys` has told the firmware exactly this: cursor to this place, one row further down, then these letters in this colour. Without letters: only the cursor, and the answer is the size.
* Else -13, -14 or -22, and nothing is drawn.
* In a command with `screen:` `sys` orders no other text between the begin of the program and its end. So row 0 and the last row are the system's.

What one sees on the screen is believed of the firmware, or only tested with pictures from QEMU, as today for print.
