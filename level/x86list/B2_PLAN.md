<!-- SPDX-License-Identifier: GPL-2.0-only -->
# B, task 2 (deferred): thin.json under way.S's real bytes

Not built yet, on the coordinator's call: `way.S` has no code yet that looks at the trap, and
SMEP/SMAP are still off there, so a big test now would be about something that changes soon.
To be built once SANDBOX says way.S is complete with SMEP/SMAP on. This page is the plan.

**Not `real.sh`** (checked and ruled out: it only runs nano's compiled `boxtables`/`boxgates` and
checks their bytes against `Tool.lean`'s `Good`, byte for byte; it never boots anything, and
thin.json's probes are raw machine-code bytes, not nano source, so they cannot go through it).

**The harness to generalize: `trip.py`/`trip.S`.** It already boots `min` (tables only) + the
real `way.S` bytes + a small driver at 0x10010000, running one program through `once` -> `load`
-> ring 3 -> a trap -> `save` -> a patched jump (at file offset 0x5017, right where `save`'s last
push ends and way.S's own "not written yet" gap begins) to the driver's own `look:`, which records
the 22-register `Stopped` frame and re-enters `load` for the next program. Today `look:` only
does this for 4 fixed, hardcoded transitions.

**To generalize:**
1. A new driver (not `trip.S` itself, a copy for this test) that, instead of 4 fixed programs,
   walks a list of N candidate programs laid out like `min.S`/`run.py`'s `codes`: each thin.json
   probe wrapped the way `probe.py`/`run_opsweep.py` already wrap it (registers that make a
   memory form run, the probe bytes, a safe ending), one program lives in a fresh 176-byte
   "never run" frame the way `trip.S`'s `start:` builds one before the first `once`.
2. `look:` records each result (the same fields `min.S`'s `trap:`/`RESULTS` already use: number,
   code, the five iretq values, our own rsp/flags) to a results table, then re-enters `load` with
   the next program's frame, until the batch of 30 is done; then signals 0x600D as `min.S` does.
3. One QEMU boot per batch of 30 (as `quiet_check.py`'s own batches already do against A), not
   one boot for all 12,665: reboot between batches, matching the existing, already-run method.
4. Wrap `quiet_check.py`'s own BOSS-hash + control-register snapshot around each batch, exactly
   as it already runs against A's `sandbox.efi` (`QUIET_CHECK.md`) - before the first real program
   of the batch (after a plain warm-up program, not before it, so the one-time `once` setup is
   not mistaken for a leak) and after the last.
5. Run all 12,665 of thin.json, not only the 10,034 that ran clean against A: some of the 2,631
   that faulted there may behave differently here (task 1 already found one concrete case of
   this shape: `call far` to the program's own selector succeeds in B, because `way.S`'s harness
   has SMAP off, where A's `sandbox.efi` has it on and always faults the return-frame push).
6. Report as a table: candidate, A's own status (from the existing thin.json/run results), B's
   status, and whether they agree - so "refused in A, runs in B" and the other way round are both
   visible at a glance, not just a count.

Risk noted for whoever builds this: since this is about a *security* claim (does anything leak
BOSS or the control registers), get the driver's register/frame layout exactly right against
`Way.lean`'s own statement of `Stopped`, not just against what seems to work - a driver bug could
give a false "clean" as easily as a real one.
