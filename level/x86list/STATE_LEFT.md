<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 2: state left between two programs (and the other direction)

Probes in `probes/`, run with `sandbox/disk.py`/`sandbox/machine.py` against the real `sandbox.efi` (cdec48c6), nothing planted.

## Into a new program: must be cleared. CONFIRMED (their own test, rerun by me)
`sandbox/test.py`'s `mark`→`x87`→`clean` (programs.S): `mark` fills work memory, all 16 YMM registers (so XMM too) and `fld1` (x87 ST0); `clean` checks every general register but the ABI's own (rax/rdx/r8/r15), all 16 YMM zero, the four memory areas zero, **MXCSR == 0x1f80 and the x87 control+tag word == reset (0x37f, tag 0xffff)** — the reset state, not merely zero. Ran it fresh (part of my reran `by_hand` suite): `ok by hand 2, max: mark x87 clean`.
Not covered by that check, and not tried here: AVX-512 (k0-7, zmm_hi256, hi16_zmm) and AMX tile state. `ring.S`'s `enter` sets `XCR0 = 7` (eax=7 before `xsetbv`): only x87+SSE+AVX are enabled. **Believed, not seen**: any AVX-512/AMX instruction on `-cpu max` (which has them) faults #UD because XCR0 doesn't enable them, so there is nothing to carry over — not run in QEMU.
* **DR0-3**: ring 3 cannot write them at all; `mov dr7` is already in the hostile suite as a fault (`dr_`, F). No channel.
* **fs/gs base**: fixed at 0 by construction — the GDT has one data descriptor, base 0, and loading fs/gs only ever gets that; `wrfsbase`/`wrgsbase` fault (`fsbase`, U in the hostile suite: CR4.FSGSBASE is off). No channel.
* **PKRU**: CR4.PKE is off (confirmed live in `SETUP_A.md`'s CR4 reading, bit 22 clear), so `rdpkru`/`wrpkru` fault #UD. **Believed, not seen**: not run in QEMU.

## The other direction: hostile DF/AC/TF/NT when ring 0 goes on
TF, NT, RF, VM are cleared by the hardware trap itself (Intel SDM; `level/BYHAND.md` step 4 lists this for `way.S`'s design, and it is true of the existing `ring.S`'s trap the same way — **believed, standard architecture, not independently tried**). **DF and AC are not**: the manual does not have the trap clear them.
* `stac` from ring 3 (`probes/flags1.S`): faults immediately, `stopped: no such instruction` (#UD: STAC/CLAC need CPL 0). So AC cannot be set that way.
* `popfq` with DF=1, AC=1 from ring 3 is NOT privileged (`probes/flags2.S`): it loads, then `int 0x80` (finish) returns the program's own status cleanly (`status 43`) — no crash, no stall.
* With DF=1, AC=1 still set, a REAL request (`probes/flags3.S`: read block 0 into the output area, then print 12 bytes) comes back **correct** (`SANDBOX DISK`), not garbled or short — so whatever `rep`-based copying `base.lean`/`sys` do on the way to answering a read, it is not thrown off by a hostile DF or AC left from the program that asked. Two probes, not the whole surface of `sys`: a request that moves more than one buffer, or a disk driver path, was not tried this way.

Nothing here is a hole. Moving to classes 5, 4, 3 (one program per name) next.
