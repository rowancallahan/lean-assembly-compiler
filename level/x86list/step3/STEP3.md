<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 3: selectors, on the newer ring.S (cdc8239c2)

Machine time: `sandbox/build.sh`/`nano/build.sh` rebuilt with `origin/keep_round1_sandbox`
(`cdc8239c2`) merged into `keep_round1_x86list` locally (not pushed there — pushes for this work
stay on `keep_round1_x86list`, per standing instructions). That commit only disables TSX, caps
`IA32_UMWAIT_CONTROL`, and adds a `cpuid`-in-ring-3 fault where the processor allows it; it
changes nothing about segment selectors.

## `sandbox/test.py` once, on the new build

120 cases, seed 1: **29/29 `ok`, 0 `BAD`** — every by-hand hostile case, both interrupt sweeps,
all three `tables` starts, every `disk` way, all three `random` batches. No regression from the
new switches. (`testpy_newring2.log`, not committed — reproducible by rerunning `test.py` against
a build with the merged `ring.S`.)

## `lar`/`lsl`/`verr`/`verw`: one program each, all 65,536 selectors in a loop

`lar.S`/`lsl.S`/`verr.S`/`verw.S`: `cx` from 0 to 0xFFFF, the instruction, fold `ZF` (and, for
`lar`/`lsl`, the 32-bit result) into `r12d` by `rol 1; xor`, report the final fold as status.
Run (`run_loops.py`) against the real box: all four finished with a plain `status N` — **no
`#GP`, no `#UD`, for any of the 65,536 selectors, on any of the four**, matching the architecture
(none of these four ever faults on a bad selector, by design: they only report failure in `ZF`).
`verr` and `verw` folded to the *same* checksum (240); consistent with this GDT having no
descriptor that is valid for one and not the other (the data descriptor is both readable and
writable; the code descriptor is neither, if it lacks the readable bit — not independently
re-derived bit-for-bit, noted rather than claimed proved).

## `mov Sreg, r/m16` for `ds`/`es`/`fs`/`gs`, over 92 selectors

92 selectors (`gen_selectors.py`): every GDT line (index 0–6) × `TI` 0/1 × `RPL` 0–3 (56), the
first two indices beyond the limit (`0x37`) the same way (16), 20 random selectors far beyond
the limit. One program per (register, selector) — 368 programs, batched 30 at a time
(`run_movsreg.py`).

**First run had a harness bug**, caught before it was reported as a finding: the `ModRM` byte
put the destination register into the *source* field (`0xC0 | regcode` instead of
`0xC0 | (regcode << 3)`), so all four "registers" actually tested `mov es, <a fixed GPR>` four
different ways. Fixed; rerun gives, for **all four of `ds`/`es`/`fs`/`gs`, identically**:
succeeds only for selector values `0x00`–`0x03` (index 0, null, every RPL), `0x18`–`0x1b` (index
3, the data descriptor, every RPL), `0x20`–`0x23` (index 4, the code descriptor, every RPL, so
it is readable) — 12 of 92. Everything else (index 1, 2, 5, 6; both indices beyond the limit;
all 20 far random; every `TI=1`) is refused. Architecturally exactly what `SETUP_A.md`'s GDT
says should happen; nothing unexpected, no escape.

## Not done this round

`int n` (0–255) and forged `iretq`/`retf` frames: `sandbox/test.py` already covers both in full
(`interrupts()`, `FRAMES`/`by_hand` part 4) and was just rerun clean above — not redone here to
avoid duplicating the box's own suite. `popfq` (32 single bits + random mixtures): not reached
this round.
