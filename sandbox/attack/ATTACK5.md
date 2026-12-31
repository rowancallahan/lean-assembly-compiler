<!-- SPDX-License-Identifier: GPL-2.0-only -->
# ATTACK5 — adversarial testing of the sandbox (sbxrev5 d1e791329) and files (filesrev5 19e050d05)

Authorized self-test, QEMU 8.2.2 TCG (no KVM) on this machine only. Image/tools: review5
(sandbox.efi nano cdec48c6, prebuilt file commands in out/p). All scripts in this dir; each is
reusable in the project's test tree. **Every attack that was run is reproduced, not just read.**
No ring-3→ring-0 escape, no forbidden-block change, and no information leak was found in
attacks 1–5. Two weaknesses are in the *checking harness* (attack 6); one entry-register note is
benign. Details below, findings first.

## Findings (by weight)

### F1. Dependency-version guards in the proof scripts are bypassed by `set -e` (checking harness). MEDIUM-LOW
- **What:** `code/ring3.sh:6-7`, `sand86.sh:7-8`, `carry.sh:7-8`, `change.sh:7-8` guard the nano/Kraken
  commit with `[ "$(git … rev-parse HEAD)" = <sha> ] && git … diff --quiet`. Under `set -e`, when the
  left `[ … ]` fails (wrong commit, or no `.git`), bash does **not** exit (a non-final member of an
  `&&` list is exempt from `-e`); the body is skipped and the script continues. So a nano/Kraken at a
  **different or modified commit** is accepted silently; only a semantically incompatible change would
  later break the build. (Confirms REVIEW5 #2, now reproduced.)
- **Repeat:** `bash attack5/guardtest.sh` prints "AFTER GUARD: script continued past a failed version
  check" and exits 0. Same construct, same lines, in the four shipped scripts (grep output in the run).
- **Repair (1 line):** replace `[ A ] && B` with `[ A ] || { echo FAIL; exit 1; }; B` (as
  `sandbox/build.sh:7` already does).

### F2. `check.sh`/`one.sh` cannot detect a *weakened* main-theorem statement (checking harness). LOW (inherent)
- **What:** the checks verify each module compiles, has no `sorry`, and uses only
  propext/Classical.choice/Quot.sound; `there.lean` verifies no used constant is missing. None of this
  inspects a theorem's *statement*. A theorem reworded to a trivially-true claim passes.
- **Repeat:** `attack5/a6/` — `one.sh WithSorry` → `FAIL: sorry`; `one.sh WithAxiom` → `FAIL: axioms`;
  but `one.sh Weakened` (`… = n ∨ True`) → **`ok`**. So fault (a) sorry and (b) extra axiom are caught;
  fault (c) weakened statement is **not**.
- **Repair:** inherent to any proof system — the statement *is* the spec; keep relying on human review
  of the top-level statements (as the reviewer did). Worth a sentence in SANDBOX.md: "the checks
  guarantee the proofs, not that the statements say what the prose says."

### F3. Ring-3 entry exposes internal window addresses beyond the documented rdi/rsi/rsp. BENIGN (note)
- **What:** at `_start` a program sees `rax=rsp=0x8AC00000`, `rdx=0x88000000`, `r8=0x82000000`,
  `r15=0x801FF000`, besides the promised `rdi=0x81000000`, `rsi=len`. These are the public window
  layout constants (README table), not secrets or firmware/kernel addresses — no leak — but more than
  the README promises. Repair: zero the unused entry GP registers, or document them.

## What was tried, how much, and whether it held

| # | attack | runs / scope | result |
|---|--------|--------------|--------|
| 1 | Full state dump at entry (16 GP, rflags, cs/ds/es/fs/gs/ss, XCR0, mxcsr, x87, xmm0-15, ymm-hi via xsave), exfil to disk; compared across fresh / after a poison program / different forbidden-block secret | 3 scenarios | identical; no diff; no poison/secret bytes; only public window addrs (F3) |
| 1 | State after each request (read/print/write/flush) — all GP (rbx,rbp,r8-r15) + ymm0 preserved, rax=answer, rdx=status | 4 requests + ymm | **held**, no corruption/leak |
| 2 | Directed privileged/undefined probes: sgdt,sldt,str,smsw,rdtsc,rdtscp,rdpmc,rdpru,cpuid,xgetbv,wrfsbase,rdfsbase,int3,icebp,into,ud0/1/2,vmcall,vmmcall,getsec,popf(IOPL/NT/IF),lock mov/nop,zmm/kmov,15- & 17-byte insns,DF/TF/AC/SSE-pending request,high-half args,overlap read→OUT,jump to code-end,non-canonical rsp,rsp in window hole | ~40 | all **stop/refuse** or legally complete; disk unchanged every time |
| 2 | `mov ds/es/fs/gs/ss`, selectors {0,1,2,3,7,8,0x10,0x18,0x1b,0x20,0x23,0x28,0x2b,0x30,0x33,0x38,0x3b,0xfff8,0xffff} | 95 | base-0 flat descriptor loads succeed (no new reach), all else #GP-stops; ss-null stops; disk unchanged |
| 2 | `int n`, every n 0..255 | 256 | all stop ("forbidden instruction or address") except 0x80 (the request gate); disk unchanged |
| 2 | Random machine code + mutated real programs (hello/block/tiny/hostile), r:2 w:3, whole disk checked after each | **3200** (8×400) | **0 hangs, 0 forbidden-block changes**; all stopped (1619 read-denied, 487 no-such-insn, 389 write-denied, 358 forbidden, 198 bad-jump, 22 time-over, 3 div) |
| 3 | Memory reuse between programs: fill 16 MiB OUTPUT + 40 MiB heap with 0xAB, end via exit/status/fault/bad-write/too-much-output/read-without-rights/timeout; next program scans | 7 modes | **all zero** at next entry — base wipes memory for every exit path |
| 3 | Read error (AHCI blkdebug): read good block then error block into same buffer | 1 | error read returns DISK(2) and buffer **all-zero** — no on-disk secret, no stale prior-read data |
| 4 | `sandbox/letters.py qemu` — hostile typed lines (backspaces, Ctrl-A/B/V, over-long, absurd partitions, bad rights/names) vs Python reference; disk must not change | 300 lines | every sentence matched reference; **disk unchanged** |
| 5A | Hostile FAT32 volumes (loop chain, cross-link, FAT→0/1/badcluster/huge, differing FATs, BPB spc=0 / huge reserved / root=0 / root huge / total>partition, odd size, deleted entry, dup name, vol-label=name, LFN bad checksum / bad order) × {ls,cat GOOD,cat VICTIM,cp,rm} | 18 vols | **no hang; nothing outside partition 3 changed; the undamaged control file stayed whole**; commands refuse with "damaged / shares space" |
| 5B | Power cut on a healthy volume: throttled directsync disk, SIGKILL at random instant during `cp SRC TARGET`; read back with **mtools + dosfstools fsck.fat** | 20 cuts | TARGET always **wholly old or wholly new** (9 old / 11 new); VICTIM always intact; fsck.fat clean (rc=0) every time |
| 6 | `one.sh` on planted sorry / extra axiom / weakened statement | 3 | sorry & axiom caught; weakened passes (F2) |
| 6 | `set -e` guard bypass in the four build scripts | reproduced | F1 |

## Not tried / could not show here (honest limits)

- **Real-processor microarchitecture (QEMU TCG):** no KVM, so nothing below the ISA is modelled —
  MDS/`verw`-cleared buffers, Spectre/Meltdown, Rowhammer, DMA, SMI, cache/TLB timing, A/D-bit write
  timing, NMI/MCE races, single-step (TF) across the gate on silicon, SEV encrypted-memory bit (bits
  46–51). The theorems also do not claim these (SANDBOX.md "Not looked at"). Timing side channels are
  out of scope here. Attack 1's register/vector/segment state *is* fully modelled and was tested.
- **TCG leniencies seen (not sandbox bugs):** an illegal `LOCK` prefix on `mov`/`nop` did **not** #UD,
  and an unmasked SSE invalid-op (`divps 0/0` with OSXMMEXCPT set) did **not** raise #XM. A real CPU
  faults; either way the program only continued/stopped and never escaped, and the disk was unchanged.
  The sandbox relies on the CPU to fault; it decodes no instructions itself.
- **TCG zero-inits guest RAM**, so a leak of DRAM *never written this session* can't be shown; a
  *base-fails-to-zero* leak **can** (attack 3 writes poison first, then checks zero) and was clean.
- **Attack 5B reordering model:** my cut test freezes the real image at write-prefix boundaries in
  execution order; it does not apply arbitrary *subsets* of writes between two flushes. The project's
  `test/crash.py` and `test/files_box.py` cover that stronger model with the same independent readers;
  I could not rebuild `files_run` to run them (toolchain below).
- **Attack 6 full rebuild:** `check.sh` (238 modules) and `ring3.sh` were **not** rebuilt here (the
  reviewer already rebuilt both clean); my elan `v4.34.1` produced oleans with an incompatible header
  vs the reviewer's and a `DuView` type-mismatch (sbxrev5 pins v4.34.1, nano pins v4.35.0-rc3), i.e. an
  environment/version reproduction issue, not a proof defect. `byte_faults.sh`/`SandBytes` (wrong byte
  in the *base* machine code) and `sand86.sh`/`carry.sh`/`change.sh` need nano trialexport + Kraken and
  ~hours each — not rebuilt. A changed byte in **ring.S/entry.S** is UNPROVEN by design (ENTRY.md) and
  is caught only by the QEMU tests, not by any proof.
