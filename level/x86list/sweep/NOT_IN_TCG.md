<!-- SPDX-License-Identifier: GPL-2.0-only -->
# thin.json, step 4: names that only ever gave #UD in the box - known to this QEMU at all?

288 names (of 1279 total in `thin.json`) gave #UD for every candidate the list has for them.
Checked each one's example bytes under `qemu-x86_64 -cpu max` (user mode, on this container's
real host, outside the box entirely — so CPL is 3 there too, but with this host's own switches,
not LeanBox's).

- **282 of 288: also SIGILL there** — this QEMU's TCG does not decode them at all, in any mode.
  The box's #UD says nothing new about LeanBox; it is a QEMU gap, already the subject of the
  "TCG implements it?" column in `CLASSES.md`'s class-5 table for the named ones that matter
  (clzero/monitorx/mwaitx/rdpru/invlpgb/getsec/SGX/uintr/umwait/tpause/xbegin and others).
- **6 of 288: ran (rc=0) in user mode on this host, #UD in the box** — all explained, none a
  finding:
  - `rdfsbase`/`wrfsbase`/`rdgsbase`/`wrgsbase`: need `CR4.FSGSBASE=1`. This host's kernel has it
    on for user processes (normal on a modern Linux); LeanBox's `ring.S` leaves it off
    (`SWITCHES_PROPOSAL.md`: "off, stays"). Exactly the documented switch, not a gap.
  - `syscall`: needs `EFER.SCE=1`. On for this host's OS, off in the box (`ring.S`, confirmed
    earlier). Same story.
  - `lock`: the LOCK prefix byte alone, with nothing after it to lock — not really "an
    instruction" on its own; trivially falls through to the wrapper's own exit syscall in user
    mode. Not meaningful either way.

No name here is evidence of a real hole — every one of the 6 is accounted for by a documented,
already-off switch, and the other 282 are a QEMU/TCG limitation already tracked elsewhere.

## Resolved: xsave/xrstor family's "forbidden" at `[rbx+0x10]`

Traced, not a sandbox finding: `rbx` (`0x82001000`) is 64-byte aligned, but `[rbx+0x10]` is not
(`0x82001010 mod 64 = 0x10`). `xsave`/`xrstor`/`xsaveopt`/`xsaves`/`xsavec` (and `fxsave`/
`fxrstor` the same way) require a 64-byte-aligned memory operand — an unaligned one is a genuine
architectural fault, and the box correctly turns it into "a forbidden instruction or address."
Confirmed directly: the same `xsave` at `[rbx+0x00]` (aligned) gives `status 1` (clean), and at
`[rbx+0x10]` with `EDX:EAX` set to `7:0` (matching `XCR0`) instead of `0:0` still faults the same
way — alignment, not the state mask, was the cause. `thin.json`'s candidates use a single fixed
`[rbx+0x10]` displacement for every memory-form opcode; that breaks the alignment-sensitive ones.
Not a LeanBox bug, a generator artifact — same as the `vzeroupper`/`vzeroall` stray-byte case above.
