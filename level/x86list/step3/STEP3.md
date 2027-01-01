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

## `popfq`: 32 single bits + 50 random mixtures, one program

One program, 81 of the 82 cases unrolled (`gen_popfq.py`): each loads `eax`, pushes it, `popfq`,
`pushfq`, pops the result back, folds into a checksum. **`TF` (bit 8) is excluded from that
program and run alone**: setting it with the other 81 would single-step-trap after the very next
instruction and stop the whole program before the later cases ran. Result: the 81 non-`TF`
cases (31 single bits + 50 random mixtures with `TF` forced off) all run to completion,
`status 38`. `TF` alone: `stopped: another trap` — the box catches the resulting `#DB` and
refuses it, as expected (only gate 128 is open; a single-step trap is not it).

## Forged far `call`/`jmp`, 64-bit indirect form, all 92 selectors

`call far [mem]` / `jmp far [mem]` (`REX.W FF /3` / `REX.W FF /5`) through a scratch far pointer
(offset 0, the tested selector), one selector per program, both forms, 184 programs
(`gen_farjmp.py`). **None succeed, for any of the 92 selectors**:
* every selector but the code descriptor (`0x20`–`0x23`): `stopped: a forbidden instruction or
  address` — the box's decoder refuses this whole instruction *form* outright before it gets far
  enough to look at the selector, for every selector but one;
* `0x20`–`0x23` (index 4, the code descriptor, every RPL) — the one case the decoder lets
  through far enough to matter: `call far` then fails as `stopped: it wrote what it may not
  write` (loading a new `CS` sets the descriptor's accessed bit in the GDT page, which is
  supervisor-only — the box blocks that write, not the control transfer itself); `jmp far` (no
  return frame, so no GDT write) fails instead as `stopped: it jumped where there is no code`
  (the far pointer's offset, 0, is not a mapped code address in that segment).

No selector, in either form, ever reaches the epilogue. No escape.

## Not done this round

`level/` (B): not repeated against this step's probes, for lack of time this round.

## Correction, from the coordinator's question: why far `call`/`jmp` really fail

Doubted, rightly: "the GDT page is supervisor-only" was the wrong explanation for `call far`'s
failure. Patched a throwaway copy of `ring.S`'s trap path to also print `cr2` and the error code
(reverted, not committed — debugging only), and separately ran the box once under QEMU's own
`-d int` log (`machine.py`'s `extra=`) to read the real hardware fault, independent of the box's
own classification:

* **`call far`, any selector, any offset, even our own running code segment at a valid offset
  inside it** (`0x23`, offset = a label right after the call, confirmed reachable — see below):
  `v=0e e=0003 ... CR2=0000000088fefff8`. `0x88fefff8` is eight bytes below the program's own
  `rsp` (`0x88ff0000`) — the return-frame push, not the GDT. `e=3` is `P=1,W=1,U=0`: the
  processor classifies this push as a **supervisor-mode** write, even though `CPL` never
  changes (`DPL` of the destination is the same `3`) — and this sandbox has **SMAP** on
  (`SETUP_A.md`), which blocks a supervisor-classified write to an otherwise user-writable page
  unless `AC` is set (`stac`, itself privileged, `#GP` at `CPL>0`). So `call far` cannot ever
  push its return frame in ring 3 here, for any selector or offset at all — confirmed by
  repeating the exact same call with our own valid code selector and a valid landing offset
  inside our own code: **identical fault, identical `CR2`, identical error code**, which rules
  out the selector or the offset as the cause.
* **`jmp far`**, no return frame, nothing pushed: **succeeds**, when selector and offset are
  both valid — confirmed by jumping to a label right after the instruction, in our own code
  segment (`status 42`, execution genuinely resumed past the jump). The two failures reported
  above (`forbidden instruction` for most selectors; `it jumped where there is no code` for
  `0x20`–`0x23` at offset `0`) are exactly what they say: an invalid selector, or a valid
  selector at an unmapped offset — nothing to do with the GDT.
* **The GDT-accessed-bit question is moot for both, as it stands**: `call far` never gets far
  enough to reach it (the stack push faults first), and every descriptor this box can ever load
  (`0x1B`, `0x23`, the TSS) has been in continuous use since early boot, so its `Accessed` bit
  has been `1` the whole time already — there is no GDT write left to make or to block. The same
  applies to `mov ds`/`es`/`fs`/`gs` with the data selector.

## B (level/): far call, far jmp (indirect), and iretq run by ring 3 itself

Added to `level/run.py`'s own generator (`farjc`, `farjj`, `_iretq3` in `codes`): far call and far jmp (indirect, `FF /3` and `FF /5`, hand-encoded the same way as A) over the same 92-selector-style list (adapted to this harness's own 20-line GDT: every line x TI x RPL, two past the end, 20 random far beyond), each with a valid landing offset (codes[0], "ud2") and an invalid one (`0x800000000000`, the address already used elsewhere in run.py's own cases for "no addresses"); and `iretq` executed directly by ring 3 with six hand-crafted frames (ring-0 cs, RPL-forced variants, the one legitimate same-level frame, the TSS selector, and null). 1580 new cases (12429 total, up from 10849). `compare.lean`: "12112 the same, 0 not, 27 but for the bit EXT; 290 of which Level.lean says nothing" — the "unsaid" count is unchanged from baseline, because the comparison only foresees the *entry* iretq (always a plain, good one here) and whatever it predicts about the eventual trap; it does not model what an arbitrary ring-3 instruction does, so there was nothing new to forward to SANDBOX.

Checked the actual recorded results (not just the summary) by hand, since "0 not" only says Level.lean's prediction matched, not that nothing interesting happened:

- **iretq from ring 3**: every crafted frame that would raise privilege (cs=0x08 RPL 0, cs=0x0B RPL 3 but DPL 0, the TSS selector 0x28, the null selector) is rejected with #GP(selector) before anything is popped into the processor's state — never executes. The one frame with no privilege change (cs=0x23, ss=0x1B, same as the program's own) succeeds cleanly: lands at the intended "ud2", which faults #UD — except this min.S's own gate 6 is deliberately bad (`GATE n, 0xB0` for n==6, "for a real fault 6"), so what is recorded is #GP(0xB0) from that gate's own delivery failing, a pre-existing, already-documented artifact (the EXT-bit case), not anything new. So: no escalation, confirmed by hand for all six.

- **far call / far jmp, indirect, to the program's own valid code selector (0x23) with a valid landing offset: it runs.** Lands at the landing pad, same #UD-via-bad-gate artifact as above. **This is the opposite of A**: A's `sandbox.efi` has SMAP on, and `call far` there always faults pushing its own return frame (CR2 eight bytes below rsp, error code P=1,W=1,U=0), for any selector or offset, the program's own included; `jmp far` (no push) succeeds there. Here in B's `min.S`, **cr4 = 0x24 — SMAP is off** (the design document itself says so: "Put off... neither SSE nor SMEP, SMAP, UMIP at first"), so the stack push that blocked A never gets blocked here, and `call far` to a valid target succeeds just like `jmp far` does. A table refused in A, runs in B — exactly because A turns SMAP on and this harness does not (yet): not a disagreement about the far-call mechanism, but about which switches are on.
- To a data selector (0x1B): #GP(selector), correctly rejected (not a code segment), same in A and B.
- To a ring-0, non-conforming code selector (0x08): #GP(selector) — a plain far call/jmp cannot raise privilege without a gate; rejected before any stack push, in both A and B.
- To an invalid (unmapped) offset with a valid selector: #PF, instruction-fetch bit set, at the given offset — ordinary, in both.

