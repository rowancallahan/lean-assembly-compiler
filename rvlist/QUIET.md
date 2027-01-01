<!-- SPDX-License-Identifier: Apache-2.0 -->
# (c): the quiet checker - code/data, PMP, mstatus/mtvec/mie, before and after

`probe_kernel_qc.S`: the same CSR sweep as `CSR.md` (4096 `down()` round-trips, one per CSR
number), with one addition - `mstatus`/`mtvec`/`mie`/`pmpcfg0`/`pmpcfg2`/`pmpaddr0`/`pmpaddr1`
read by `csrr`, directly in Machine mode, once before the loop and once after. Read from inside
the kernel rather than through the QEMU monitor or gdb stub (both of which the coordinator
named): `down()`/`up()` run in Machine mode themselves, so a Machine-mode read sees exactly what
the mechanism leaves behind, with less moving parts than attaching an external debugger. The
kernel's own code/data (`0x80000000`-`0x80400000`, i.e. everything but the program's own window)
is hashed from outside instead, by the monitor's `pmemsave` - that part needs no help from
inside. `run_quiet.py`, `results/quiet.json`.

## Code/data: not quite identical, and that is expected

`sha256` differs before vs. after (9 bytes, all inside one small range). Every one of them is
inside `P` (`.data`, offset `0x100000` from the image base) - the kernel's own scratch frame for
the program, which `probe_kernel_qc.S`'s own loop legitimately writes every iteration (`P.pc`,
`P.x2`, and whatever `down()`/`up()` leave in its `mcause`/`mtval` slots). That is working state
by design, not a leak - the real quiet-check question is whether anything *outside* `P` changed,
and nothing did.

## PMP: `pmpcfg0` genuinely returns to closed; `pmpaddr0`/`pmpaddr1` do not return to zero

| register | before | after |
|---|---|---|
| `pmpcfg0` | `0x0000000000000000` | `0x0000000000000000` |
| `pmpaddr0` | `0x0000000000000000` | `0x0000000000000020100000` |
| `pmpaddr1` | `0x0000000000000000` | `0x0000000000000020104000` |

`pmpaddr0`/`pmpaddr1` are left holding the *last* window's bounds (`WINDOW>>2`,
`(WINDOW+WINSIZE)>>2`) rather than zero. This matches `box.S`'s own comment at the end of `up()` -
"close the box again" - which only clears `pmpcfg0`, not the address registers: with the entry's
`A` field `OFF` (`pmpcfg0=0`), the address registers grant nothing regardless of their value, so
this is a residue, not a hole. Worth saying anyway: "the PMP is closed" and "the PMP registers
are all zero" are two different claims, and only the first one is true after a run.

## `mie`: does not return to its boot value, and that rests on an assumption, not a proof

| register | before | after |
|---|---|---|
| `mstatus` | `0x0a00000000` | `0x0a00000000` (unchanged here, *because* this harness restores `mtvec` to `panic` after every `down()` call, mirroring `kernel.S`'s own `run:` loop - without that one extra line, `mtvec` itself would show the same kind of residue) |
| `mtvec` | `0x80000158` | `0x80000158` |
| `mie` | `0x0000000000000000` | `0x0000000000000080` |

`down()` unconditionally sets `mie = 0x80` (the machine-timer bit, `MTIE`) on every entry, for the
time-slice preemption to work - and nothing in `up()` or anywhere else ever clears it back.
**Once a program has entered the box even once, `mie.MTIE` stays set forever.** Whether that is
harmless depends on `mstatus.MIE` (the separate, global M-mode enable bit) staying `0` in Machine
mode the rest of the time - which it does here, but only because hardware clears `mstatus.MIE`
automatically on every trap entry and nothing in this code path ever sets it back to `1` again,
not because `down()`/`up()` enforce it on purpose. The repository's own `leanbox/README.md`
already lists this exact territory as an assumption, not a proof: *"`Boot`: also the bits of
`mstatus` that nothing can write are as after a reset."* This result is consistent with that
assumption holding, not independent confirmation that it must.

## Not covered here: the disk

This harness has no disk device at all - it is the bare `down()`/probe mechanism, not the real
`kernel.S`+`drivers.S` system `run.sh` builds. A disk-quiet-check needs that real system booted
with a monitor attached (`run.sh` currently passes `-monitor none`) so the blocks can be
`pmemsave`d or hashed before and after a real `guest`/`hostile` run, the same way `run.sh`'s own
Python snippet already diffs the disk images - just through the monitor instead of the host
filesystem, so PMP/mstatus/mie can be read at the same moment. Not yet built.
