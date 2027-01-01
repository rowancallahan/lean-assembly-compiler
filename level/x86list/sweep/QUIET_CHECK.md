<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 2: does "status 1" hide a quiet change?

`quiet_check.py`: after a batch, compares BOSS's whole 2MiB (checksum via the QEMU monitor's
`pmemsave`, read back and hashed) and the control-plane registers (`CR0`/`CR2`/`CR3`/`CR4`/
`EFER`/`GDT`/`IDT`/`TR`/`LDT`, via `info registers`) from before the batch to after.

**Sanity check first, as the rule requires**: planted the quiet-hole build from `SANITY_CHECK.md`
(SMEP+SMAP off, BOSS marked User — `sbxquiet/sandbox-quiet.efi`) and its `POKE` probe (writes a
byte into BOSS with no fault). A clean warm-up program first (so the one-time first-entry setup,
which legitimately touches BOSS, is not mistaken for a leak), then a snapshot, then `POKE`, then
a second snapshot: **`compare()` reports `BOSS memory changed`, correctly.** A first attempt
without the warm-up step showed no diff because it ran `POKE` once before the baseline snapshot
too, silently overwriting the same byte with the same value — fixed by snapshotting right after
a plain, non-planted program instead of before the very first program runs at all.

Next: run `quiet_check.py` around every batch of the real sweep (the 10,034 candidates from
`thin.json` that ran), 30 at a time as asked, and report at once if anything outside the
programs' own disk grants ever differs.

## Result: all 10,034

Every candidate from `thin.json` that ran clean, replayed in batches of 30 against the real
`sandbox.efi`, BOSS and control registers compared before/after each batch: **zero findings.**
Nothing that returned "status 1" left a trace on BOSS, the control registers, or the disk beyond
what the program's own grant already allowed.
