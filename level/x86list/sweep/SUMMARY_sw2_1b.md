<!-- SPDX-License-Identifier: GPL-2.0-only -->
# One-byte map, redone per the coordinator's fix (sweep2.py)

Every GPR but rcx/rsp preset to the WORK area (writable, `0x88000000+0x1000`); rcx=1; rsp also in WORK;
every opcode tried at all 8 `/reg` values x {mod=00 (memory, `[rbx]`), mod=11 (register, `rbx`)} = 16
candidates; the four moffs forms (`A0`-`A3`) get the WORK address embedded instead of a ModRM byte.
256 opcodes x 16 - 4 opcodes x 15 (moffs forms collapse to 1 candidate, not 16) = **4036 candidates**,
every one of them actually run in the box, one QEMU boot per batch of up to 150, disk compared
before/after every batch (never changed).

**The count that matters**:
- **executed: 4036 / 4036** (100% of the one-byte map's candidates — no prefix yet; see below)
- **#UD, by result**: 441 candidates
- opcodes with >=1 #UD candidate: 39
  - 23 of those are #UD at **every** `/reg` (objdump itself already calls the bare opcode `(bad)`) —
    ordinary unassigned one-byte opcodes.
  - **16 are group opcodes where only some `/reg` or `mod` values are valid and others are #UD**,
    exactly the case the coordinator flagged as missed by the old harness:
    `0f`(itself a map-escape, not a real UD, but counted since 0F alone with no second byte in our
    probe shows as UD — an artifact of how this map is split, not a real finding), `8c`/`8e` (mov
    seg: UD for some `/reg` row values that don't name a segment register), **`8d` (`lea`): #UD
    at `mod=11` for every `/reg` — the classic case, LEA with no memory operand is #UD** — `d5`
    (old `aam`, imm8 form, not this encoding), `d9`-`df` (the x87 ESC opcodes, many reserved
    `/reg`+`modrm` combinations inside them), `f0` (`lock` prefix byte, not a real opcode here),
    `f1` (`icebp`/`int1`, undocumented, UD under some decodes), `f6`/`f7` (`test`/`not`/`neg`/
    `mul`/`imul`/`div`/`idiv` group: `/reg`=0,1 are both `test` — not UD, but a different operand
    shape than the rest of the group — and this is exactly visible now), `ff` (`inc`/`dec`/`call`/
    `jmp`/`push` group: `/reg`=7 is reserved, UD).
- **other outcomes**: 2053 clean (`status 1`); 837 "read what it may not" (now against the WORK
  page, not the old read-only CODE page, so these are real); 358 "a forbidden instruction or
  address"; 142 "jumped where there is no code"; 90 timed out (loop-shaped candidates, their own
  class, as expected); 80 "wrote what it may not write"; 8 "a division" (division-by-whatever the
  probe's registers produced); 26 candidates printed back all-zero bytes (the WORK page's own
  untouched content) via whatever the misdecoded bytes happened to form — looked at individually,
  none of them read BOSS or any forbidden block; a harmless side-effect of fuzzing raw bytes, not
  a finding.
- **never tried yet** (by this new, corrected harness): the 0F, 0F38, 0F3A maps, and every prefix
  (66/F2/F3/REX.W/F3+REX.W) for the one-byte map itself — next.

No crash, no triple fault, no disk byte outside what a program's own `w:`/`s:` grant allowed, every
batch. Full raw results: `run_sw2_1b_none.json` (not committed — 4036 entries, regenerate with
`sweep2.py`).
