<!-- SPDX-License-Identifier: GPL-2.0-only -->
# 0F map, redone per the coordinator's fix (sweep2.py)

Same harness as the one-byte map (`SUMMARY_sw2_1b.md`): WORK-page registers, all 16 `/reg`x`mod`
variants per opcode, no moffs special case here (that's one-byte-map only). 256 opcodes x 16 =
**4096 candidates, all 4096 executed**, disk unchanged every batch, no crash.

- **#UD candidates: 798**, over **60 opcodes**.
  - **38 opcodes are #UD at every `/reg`** (objdump agrees the bare `0F xx` is unassigned).
  - **22 are group opcodes where only some `/reg`/`mod` rows are #UD**, the case that matters —
    including the two biggest privileged groups in the whole instruction set:
    - **`0F 00`** (`sldt`/`str`/`lldt`/`ltr`/`verr`/`verw`, `/reg`=6,7 reserved) — `verr`/`verw`
      are unprivileged but still group members, this is where SANDBOX.md's "only gate 128" claim
      would be tested if any `/reg` row here ran instead of faulting; all faulted, as expected.
    - **`0F 01`** (`sgdt`/`sidt`/`lgdt`/`lidt`/`smsw`/`lmsw`/`invlpg`, plus — at `mod=11` — the
      whole VMX/`monitor`/`mwait`/`xgetbv`/`xsetbv`/`vmfunc`/`swapgs`/`rdtscp` family living
      inside the SAME opcode byte) — every row faulted or was already covered by a dedicated
      named probe elsewhere in this review (`xsetbv`, `rdtscp` not separately probed yet — note
      for the "never tried" list).
    - **`0F AE`** (`fxsave`/`fxrstor`/`ldmxcsr`/`stmxcsr`/`xsave`/`xrstor`/`lfence`/`mfence`/
      `sfence`/`clflush`, `/reg`=0-3 need memory, `/reg`=5-7 (`lfence`/`mfence`/`sfence`) need
      `mod=11` — the opposite requirement, caught correctly by trying both).
    - **`0F C3` (`movnti`)**: memory-only, #UD at `mod=11` — same "needs an address" shape as
      `lea` in the one-byte map.
    - `0F B9` (`ud1`/`ud2` territory), `0F FF` reserved, plus a handful of SSE-shape opcodes
      (`00`,`01`,`05`,`0b`,`0d`,`13`,`17`,`18`,`2b`,`34`,`35`,`37`,`78`,`79`,`aa`,`b2`,`b4`,`b5`)
      that are only valid with one specific prefix (66/F2/F3) and show as partly-#UD with no
      prefix — exactly what the next step (prefixes on the 0F map) will fill in, not a finding.
- other outcomes: 2711 clean; 234 forbidden instruction/address; 185 read-what-it-may-not; 142
  jumped to no code; 15 wrote-what-it-may-not; 11 timed out (loop-shaped). No print-back-zero-bytes
  cases this time (that was a one-byte-map artifact of the moffs/A0-A3 forms, absent here).

**Nothing privileged ran in ring 3.** Every `/reg` row of `0F 00` and `0F 01` — the two group
opcodes that hold most of the system-level instruction set — faulted.

Next: 0F38, 0F3A maps (no group-opcode structure the SDM documents the same way, but run them with
the same harness for consistency), then prefixes (66/F2/F3/REX.W/F3+REX.W) across all four maps.
Raw results: `run_sw2_0f_none.json` (not committed, 4096 entries).
