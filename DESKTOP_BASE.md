<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The base of the window manager: what is open, and what of the trusted screen's proof can be used again
On paper, with one trial. **Open today:** `obey` and `Booted` in `desk/proofs` say what the base does with a record and how it begins; that its machine code does so is believed, not proved. All theorems about the screen (`screen_is`) stand on it.

## What is different in this base
`desk/base.py` makes it from `start/base.lean` by replacing text. Everything else is the same, instruction for instruction.
1. **The start** asks three things more, between the screen and the files: GetTime's place in the runtime services, CreateEvent (a timer), SetTimer (each half second). An error leads to STOP.
2. **The wait** is for two events. For a key as before; for the timer GetTime, 16 bytes; an error leads to STOP. A 0 or 1 says which.
3. Three programs in place of 42; number 2 gives the records, not 15. 1 MiB of room for fonts and files, not 64 KiB.

## The trial
`desk/replay.sh OUT ../nano` takes the modules of `proofs/` as they are, changes the numbers of point 3, and lets Lean check them on the text of the changed base. **Checked, 158 theorems:**

| module | about | |
|---|---|---|
| Base, Machine, Pieces, Reads | the records, the contract of the firmware, the steps, how a record is read, STOP | whole |
| Moves, Calls, Drawing | the records copy, poke, run a program, draw | whole |
| Gates | read a disk; the wait for a key | the wait is left out: it has changed |
| Begins, Finding, Scanning, Ready | the start: memory to zero, console, disks, screen | up to the screen; the end is left out: it has changed |

**And down to the bytes, 71 theorems more** (`desk/replay.sh OUT ../nano x86`): Part, Bytes, Calls86, Sem86 of `code/`: on Kraken's model each instruction of this base does what the abstract machine does, and a program of nano is started and comes back as its theorem wants it.

This is **not** a proof of the changed base. It says that these pieces need no new work.

## What is missing
1. **The contract** (`Asks`, `Reply` in Machine.lean) for four functions: CreateEvent, SetTimer, GetTime, and WaitForEvent on two events: it says 0 or 1, and nothing else is changed. New assumptions about the firmware, to be read by a person. One table more is read, that of the runtime services. The other events of the contract become a list, keys and times, instead of keys only.
2. **The wait**: like `key_ok` (43 lines), with two ways out.
3. **The end of the start**: like `last_ok` (94 lines), with three more calls. `Home`, what the loop keeps, gets three places more: the two events and GetTime.
4. **One record** (`round` in Turns.lean) can be used as it is but for the wait. The rest of Turns, Whole, Start, .. is about the shell and its disks: not usable. Its place takes `screen_is`, which is proved.
5. **The two models are one**: `Desk.obey` against `Base.obey`. The same words, but ours has the screen as lines and no program that gives up. A short proof, by cases. That no program gives up needs nano's theorem and the bounds in `Checked.lean`: enough memory, no list over 2^21; `desk/x86.sh` proves both for each program.
6. **Down to the bytes**: Bytes and Calls86 are done; System.lean and Image.lean again, with our `Good` in place of the shell's.

Estimated, not measured: 600 to 900 lines, most of them for 3 and 6.

## Found on the way
- A clock of the firmware that fails once stops the machine: GetTime may give an error, and UEFI allows it. Better: no time then, and the wait goes on. That is one jump more, and should be done before the proof.
- The base still looks for disks and stops if there is none or an error comes, though nothing here reads one. Without them the start is shorter, and so is its proof; but then Finding and Scanning fall away and Ready changes. To decide: I would keep them until the files come from a disk.
- What would stay assumed in any case: the firmware within its contract, `entry.S`, Kraken's model, as for the trusted screen (ASSUMPTIONS.md).

## Order
First the clock's error and the contract, read by the owner; then 2, 4 and 5, which give `screen_is` for the machine code from the first wait on; then 3; last 6.
