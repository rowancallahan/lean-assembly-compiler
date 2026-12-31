<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The base of the window manager: what is proved, what is open, what has to be believed
`desk/base.py` makes this base from `start/base.lean` by replacing text. Checked by `desk/base.sh OUT CHK ../nano x86`, two minutes.

## Open
- **What is assumed**, in one list: `Assumed` in `desk/base/x86/OnX86.lean`. Above all the firmware (`Gate`, `Reply`, the table below) and `start/entry.S`.
- **Joined by eye, not by Lean:** `Meant` there wants of each program what its theorem `means` says (`desk/x86.sh`). The two stand in different files with different modules loaded; that they are the same sentence nobody checks but the reader.
- **Tested only:** that the bytes in the image are what nano's compiler, as a Lean function, gives (`made`; nano's compiled compiler made them), and that the files meet `Setup` (`desk/test/Table.lean`).

## Proved
- **`desk_right`** (`desk/base/x86/OnX86.lean`): for the bytes of the image on Kraken's x86-64, after any number of steps, whatever the firmware answers within its contract: each time the machine has waited, every byte of the picture of the state was on the screen; and it has touched no memory that is not its own, and has not faulted.
- **`desk_goes_on`**: with a firmware that is `Able` it comes to its n-th wait and back from it, for each n. Without `Able` it may be at STOP.
- `machine_right` (`desk/base/Right.lean`), the same for the abstract machine, from which these two follow: from the first instruction of the base on, for any number of keys and ticks, in whatever order they come: the machine comes to each wait, and at each wait every byte of the picture of the state is on the screen; or it says STOP, and that only if the firmware is not `Able`. Whether GetTime works or not does not matter.
- All of them are false for a screen that stays as it is although a tick brought a new time (`stale_is_wrong`). And what they promise does not hold at the start already (`not_yet`).
- `obey_same`: what `screen_is` believed of the base (`Desk.obey`) is what the machine code does (`Base.obey`, `round`).
- `wait_ok`, `clock_ok`: the wait for two events; the timer at the start.

Of the trusted screen's proof 13 modules are used, by a script (`desk/replay.py`), with other numbers and the contract below; six more for the bytes. New: `desk/base/`, about 480 lines.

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
