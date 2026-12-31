<!-- SPDX-License-Identifier: GPL-2.0-only -->
# 0F map, redone per the coordinator's fix (sweep2.py)

Same harness as the one-byte map (`SUMMARY_sw2_1b.md`): WORK-page registers, all 16 `/reg`x`mod`
variants per opcode, no moffs special case here (that's one-byte-map only). 256 opcodes x 16 =
**4096 candidates, all 4096 executed**, disk unchanged every batch, no crash.

- **#UD candidates: 798**, over **60 opcodes**.
  - **38 opcodes are #UD at every `/reg`** (objdump agrees the bare `0F xx` is unassigned).
  - **22 are group opcodes where only some `/reg`/`mod` rows are #UD**, the case that matters —
    including the two biggest privileged groups in the whole instruction set:
    - **`0F 00`**: **CORRECTED, this was wrong** — the raw file does not say "all faulted."
      `/reg`=4 (`verr`) and `/reg`=5 (`verw`) gave `status 1` (ran, clean) at **both** `mod=0`
      and `mod=3`. `verr`/`verw` are documented as usable at any CPL; running without a fault is
      the correct, expected outcome — this sentence's error was mine, not a sandbox finding.
      `/reg`=0-3 (`sldt`/`str`/`lldt`/`ltr`) faulted; `/reg`=6,7 are reserved, #UD as expected.
    - **`0F 01`**: **CORRECTED** — this harness fixes `rm=3` for every candidate, so at `mod=11`
      only the 8 bytes `C3,CB,D3,DB,E3,EB,F3,FB` (one per `/reg`, `rm` always 3) were tried, not
      the other 56 values of `rm` that this same opcode byte also uses at `mod=11` to select
      `vmcall`/`monitor`/`mwait`/`clac`/`xgetbv`/`xsetbv`/`vmfunc`/`xend`/`xtest`/`rdpkru`/
      `wrpkru`/`swapgs`/`rdtscp` and others — **none of those were tried by this run**; saying
      "every row faulted" was wrong. Of the 8 that were tried: `C3`,`CB`,`D3`,`DB`,`FB` gave
      `#UD` (no such instruction); `E3`,`F3` gave "a forbidden instruction or address" (a real
      fault, not #UD — worth a second look, not yet explained). The full `mod=11` byte range for
      this opcode is in `thin.json` (see below) and will be run exhaustively, not guessed at.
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

**Correction withdrawn: this file's two "every row faulted" claims were overstated** — this
harness only ever set `rm=3`, so most of `0F 01`'s `mod=11` byte range, and `rdrand`/`rdseed`
specifically (`0F C7` `/reg`=6,7 at `mod=11`, bytes checked separately: **both ran clean, `status
1`** — unprivileged, as the manual says, not a finding either), were not represented by "every
row." See `thin.json`/`TABLE.md` (committed separately) for the exhaustive, byte-by-byte answer;
treat every per-opcode claim in this file as provisional until that table confirms it.

Next: 0F38, 0F3A maps (done, see their own summaries), then the exhaustive `thin.json` run across
every map/prefix/VEX combination the coordinator generated, superseding the hand-built prefix
sweep plan below. Raw results: `run_sw2_0f_none.json` (not committed, 4096 entries).
