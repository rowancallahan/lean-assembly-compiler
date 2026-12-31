<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The base of the window manager: what is proved, what is open, what has to be believed
`desk/base.py` makes this base from `start/base.lean` by replacing text. Checked by `desk/base.sh OUT CHK ../nano x86`, two minutes.

## Open
- **What is assumed**, in one list: `Assumed` in `desk/base/x86/OnX86.lean`. Above all the firmware (`Gate`, `Reply`, the table below) and `start/entry.S`.
- **Tested only:** that the bytes in the image are what nano's compiler, as a Lean function, gives (`made`; nano's compiled compiler made them), and that the files meet `Setup` (`desk/test/Table.lean`).

## Proved
- **`desk_on_x86`** (`desk/join/Joined.lean`): `desk_right` with the texts of our three programs; what they mean is proved, not assumed (`texts_meant`).
- **`desk_right`** (`desk/base/x86/OnX86.lean`): for the bytes of the image on Kraken's x86-64, after any number of steps, whatever the firmware answers within its contract: each time the machine has waited, every byte of the picture of the state was on the screen; and it has touched no memory that is not its own, and has not faulted.
- **`desk_goes_on`**: with a firmware that is `Able` it comes to its n-th wait and back from it, for each n. Without `Able` it may be at STOP.
- `machine_right` (`desk/base/Right.lean`), the same for the abstract machine, from which these two follow: from the first instruction of the base on, for any number of keys and ticks, in whatever order they come: the machine comes to each wait, and at each wait every byte of the picture of the state is on the screen; or it says STOP, and that only if the firmware is not `Able`. Whether GetTime works or not does not matter.
- All of them are false for a screen that stays as it is although a tick brought a new time (`stale_is_wrong`). And what they promise does not hold at the start already (`not_yet`).
- `obey_same`: what `screen_is` believed of the base (`Desk.obey`) is what the machine code does (`Base.obey`, `round`).
- `wait_ok`, `clock_ok`: the wait for two events; the timer at the start.

Of the trusted screen's proof 13 modules are used, by a script (`desk/replay.py`), with other numbers and the contract below; six more for the bytes. New: `desk/base/`, about 1200 lines; more than half of them show that the claims can fail.

## Can the claims fail? And do they say anything?
`Leads` says what is so *whatever the firmware answers*, up to an end. Such a statement is empty if the end is there at the start, or if the firmware has no answer. So:

- **The end is not there at the start** (`not_yet`), and `Comes' n` asks for `n` screens seen at waits that have passed.
- **Two bases with one mistake each** go through the same files (`desk/bad.sh`); the claim (`desk/base/Claim.lean`) is the same file, the code `prog` in it is theirs:

| the mistake | | at the bytes |
|---|---|---|
| `first`: the first record says "wait", before anything is drawn | `first_is_wrong : ¬ Claim prog` | `first_wrong86` |
| `late`: behind a tick the time is thrown away; the first picture is right, the second is not | `late_is_wrong : ¬ Claim prog` | `late_wrong86` |

- **All assumptions can be true at once** (`Witness.lean`, `claim_applies`): a small firmware, files, programs and memory for which each is proved; and this firmware has an answer to everything that the base may ask (`answers0`). `¬ Claim prog` rests on it, without any condition.
- `first_wrong86` and `late_wrong86` have conditions: all that `desk_right` assumes, and that the firmware answers (`Answers`). No example of these is built for Kraken: it would have to contain the compiled programs.
- `screen_is`: `screen_first`, `screen_late`, with the first record and what is written down of an event as parameters. `obey_same`: `obey_wrong`, for a base that does not draw.
- `on_x86`: one start has one answer (`one_answer`), so a code that computes `g` does not fulfil the claim for `f` (`claim_wrong`, if there is a start for an input for which they differ); and the end is not at the start (`not_at_start`).

## If the clock fails
GetTime may fail, or give what is no time. Then the machine goes on, and the clock shows dashes: a failure is written down as 16 times 0, and the clock shows a time only if it is `Sane`: year 1900 to 9999, month 1 to 12, day 1 to 31, hour below 24, minute and second below 60. `no_false_time`; false if only the month is looked at, as before (`month_only_does_not`). The 31st of February is not noticed.
Not tested in QEMU: its clock does not fail.

## What has to be believed of the firmware, and is new
All else is as in ASSUMPTIONS.md: the gate, the other functions, `entry.S`, the tables that stay as they are (one more now, that of the runtime services). In Lean: `Reply` in the changed Machine.lean, UEFI 2.10 in brackets.

| assumed | in one sentence | if it is false |
|---|---|---|
| CreateEvent (7.1) | It writes the 8 bytes of a new timer where we say, and nothing else in our memory or on the screen; it says 0 only if it did. | Something of ours may be overwritten: nothing is proved then. |
| SetTimer (7.1) | It changes nothing in our memory or on the screen. | The same. |
| WaitForEvent on two events (7.1) | It writes 8 bytes where we say, and nothing else; if it says 0, these are 0 for a key and something else for the timer. | A key is taken for a tick or a tick for a key: one key is lost, or the clock reads the time once more. If it writes elsewhere: nothing is proved. |
| GetTime (8.3) | It writes 16 bytes where we say, and nothing else; if it says 0, these are the time. | The clock shows a wrong time; the picture is still the one for that time. If it writes elsewhere: nothing is proved. |
| `Apart` | None of these lies at the address of WaitForEvent. | Plain. |
| `able` | On a good firmware CreateEvent, SetTimer and WaitForEvent say 0. | STOP; nothing wrong is shown. |

**Not said:** that a tick comes each half second, or at all. If the timer never ticks, the clock stands still and shows an old time. No theorem excludes this; but it shows seconds, so one who looks for two seconds sees that it stands.
What speaks for the table: QEMU with OVMF works so in all our runs (`desk/test/qemu.py`); the memory was not compared call by call, as `test/gate.py` does for the trusted screen.

## Kept as it is
The base still looks for disks and stops if there is none, though nothing here reads one: until files come from a disk.

## How the base is made
The base is `start/base.lean` with a few replacements made by a script, as `nano/next/base.py` does it; `entry.S` stays as it is. A third nano program, `desk`, says in records what the base does next: run `step`, run `paint` for some lines, draw them, wait.
**New in the base: one thing, the clock.** At the start CreateEvent and SetTimer (each half second); the wait is for a key or the timer; at the timer GetTime. The time is the firmware's clock, without a time zone.
**The picture's way:** `paint` gives lines of the whole width, CopyMem puts them into the firmware's framebuffer. After a tick only the lines in which a clock has its digits, after a key all of them. That the other lines need not be drawn is a theorem (`quiet`).
**What is in the image:** two fonts of nano (JetBrains Mono), a picture as PPM (P6, 8 bits), a few texts. All of it is in the input of `paint`, so below 1 MiB in all. PNG needs inflate: later.

## Speed and memory
Measured on 2026-12-31, 100 lines of 1280 pixels, native x86-64 in a cloud machine: 15 ms for a text or a picture (20 ms in the first version), 2.5 ms for black.  Estimated from the slower figure: the whole 1280 x 800 in 0.16 s, the lines of a clock in 0.02 s; 1920 x 1080 in 0.33 s. A list in nano ends at 2^21 bytes, so the picture is made in pieces of at most 100 lines.

## All theorems about the programs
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
| (i) `picture_shown`, `marked_faithful`, `marked_says` | a picture pane draws the pixels of its file: with room for it, pixel (i, j) is a square of z by z in its place, all around is black; if a part does not fit, the right or the lower edge is red | rows and columns exchanged (`turned_is_not`); the zoom forgotten (`unzoomed_is_not`); the first version, which cut without a mark (`unmarked_does_not`) |
| (j) `list_shown`, `marked_is_opened` | the list draws the names of the files; with room for a line, exactly the file that Enter opens is there in yellow | a list that does not move with the mark (`unmoved_does_not`) |
| (k) `only_whole` | no half line at the bottom | the first version (`half_is_not`) |

(a) to (d) and (f) to (k) are about the specification; the marks and the proof that they are unambiguous are those of the trusted screen, taken from its files when `check.sh` runs. That the programs do it, as Lean functions: `runs_eq` (`step`), `paint_is` (`paint`), `screen_is` (all three with the records of `desk`). Down to machine code: `on_x86` (`desk/x86.sh`) for each of the three, on Kraken's model of x86-64: the code ends with the output that the Lean function says.
**The whole, on the processor:** `desk_right` says (e) of the bytes of the image on that model, with the base that runs them. **Open** is what it assumes: the firmware with its timer and its clock, `entry.S`, and two things that are only tested or joined by eye: DESKTOP_BASE.md. That the files in the image meet the conditions of the theorems is computed by `desk/test/Table.lean`, not proved.
**Not said by any theorem:** how fast the clock goes, or that it goes; what a file that is no whole picture looks like; whether a red edge is the mark or belongs to the picture.

Two more: `cut_is_marked` (`Marks.lean`): letters that do not fit are never left out without the red mark; false for the first version, whose lines just ended. `clock_keeps_lines`: a clock draws the same in all lines but its own, whatever the time, so `quiet` holds; false for one whose text reaches a line further down.

## Tests
`desk/test/fuzz.py`: random sessions, two of three nasty (screens of a few pixels, splitting until it is refused, closing the last pane, very long names, empty files): `step` in machine code against the specification, `paint` and `desk` against their Lean text. `faults.sh`: 29 planted mistakes, all noticed. `qemu.py`: random keys in QEMU, each pixel of the screen compared with the Lean text.

## How to run it
    desk/build.sh OUT ../nano                  # OUT/desk.efi: EFI/BOOT/BOOTX64.EFI on a FAT32 stick
    desk/check.sh CHK ../nano                  # the theorems
    desk/test/fuzz.py OUT CHK ../nano 300      # then desk/test/faults.sh OUT CHK ../nano
    desk/test/qemu.py OUT CHK ../nano 14 SEED
    desk/base.sh OUT2 CHK ../nano              # the base; with x86 behind it: its bytes, too
    desk/x86.sh OUT CHK ../nano                # nano's theorem for the code of the three programs; needs Kraken in ../deps/kraken
    desk/join.sh OUT OUT2 ../nano               # both in one theorem; after base.sh with x86
    desk/bad.sh OUT3 CHK ../nano x86           # two bases with a mistake
