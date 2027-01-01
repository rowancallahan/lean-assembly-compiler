# The screen (step 2 of KEYS.md): what would be built, and the words that change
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
