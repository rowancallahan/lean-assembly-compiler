<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The base of the window manager: what is proved, what is open, what has to be believed
`desk/base.py` makes this base from `start/base.lean` by replacing text. Checked by `desk/base.sh OUT CHK ../nano x86`, two minutes.

## Open
**The last step down to the processor.** `machine_right` below is about the abstract machine of `proofs/Machine.lean`. That the bytes do the same on Kraken's x86-64 is proved for each instruction (`exec_ok`) and for the call of a program (`called`), but not yet put together to one theorem about the image, as `code/System.lean` and `code/Image.lean` do for the trusted screen. Estimated: 200 to 400 lines, mostly theirs.

## Proved
- **`machine_right`** (`desk/base/Right.lean`): from the first instruction of the base on, for any number of keys and ticks, in whatever order they come: the machine comes to each wait, and at each wait every byte of the picture of the state is on the screen; or it says STOP, and that only if the firmware is not `Able`. Whether GetTime works or not does not matter.
- It is false for a screen that stays as it is although a tick brought a new time (`stale_is_wrong`).
- `obey_same`: what `screen_is` believed of the base (`Desk.obey`) is what the machine code does (`Base.obey`, `round`).
- `wait_ok`, `clock_ok`: the wait for two events; the timer at the start.

Of the trusted screen's proof 13 modules are used, by a script (`desk/replay.py`), with other numbers and the contract below; four more for the bytes. New: `desk/base/`, about 420 lines. Before: 600 to 900 were estimated.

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

**Not said:** that a tick comes each half second, or at all. If the timer never ticks, the clock stands still and shows an old time that looks like the present one. No theorem excludes this.
What speaks for the table: QEMU with OVMF works so in all our runs (`desk/test/qemu.py`); the memory was not compared call by call, as `test/gate.py` does for the trusted screen.

## Kept as it is
The base still looks for disks and stops if there is none, though nothing here reads one: until files come from a disk.
