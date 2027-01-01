<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 3: the slow pass - groups switched ON one at a time, against A alone

Not committed as the real `ring.S`: a scratch copy of `sandbox/` per group, one CR4 bit (or MSR
bit) flipped at a time, nothing else changed, rebuilt with `sandbox/build.sh` against the same
nano commit as A, run the same way `sweep/run_opsweep.py`/`quiet_check.py` already do. For each
group: the instructions that need it (thin.json's own entries for that mnemonic, where it has
them), and the BOSS-hash + control-register snapshot from `quiet_check.py` around the run.

Two probes from `thin.json` needed a different register wrapper than `run_opsweep.py`'s (which
only sets `rax`): `wrpkru`/`rdpkru` need `ecx=0` (and `wrpkru` also `edx=0`) by the manual, not
whatever is left over; the memory forms of `sgdt`/`sidt`/`sldt`/`str`/`smsw` need their own base
register (`rbx` here) pointing somewhere real, not wherever `rax`-only leaves it. First attempts
with the plain wrapper showed PKE's `wrpkru` and several UMIP memory forms as faulting - **that
was the wrapper, not the switch**: redone with `probe.py`'s own convention (valid addresses in
`rbx`/`rsi`/`rdi`/`rbp`, `rcx=0`, `rdx=0`), every one of them ran clean. Said here so the numbers
below aren't read as a finding about PKE or UMIP that isn't there.

| group | what a program can do then | does the ring alone hold | what leaks |
|---|---|---|---|
| **FSGSBASE** (CR4.16) | `rdfsbase`/`wrfsbase`/`rdgsbase`/`wrgsbase` (8 forms in thin.json, `#UD` before) all run | yes | nothing: BOSS hash, control registers, disk all unchanged across the batch |
| **PCE** (CR4.8) | `rdpmc` (7 forms, `#GP` "forbidden instruction" before) - **inconclusive here**: with PCE on it changes to `#UD` ("no such instruction"), in both wrappers. QEMU/TCG without KVM does not model a performance-monitoring unit at all, as far as this run can tell; a real processor's answer (sensible counter or `#GP` for one that is not there) cannot be seen in this box. Needs real hardware or KVM, not TCG, to test for real | n/a (untested) | n/a |
| **TSD off** (CR4.2 cleared) | `rdtsc`/`rdtscp` (14 forms, `#GP` before) all run | yes | nothing changed |
| **PKE** (CR4.22) | `rdpkru`/`wrpkru` (4 forms, `#UD` before) all run, once the wrapper gives them `ecx=0`/`edx=0` as the manual requires | yes | nothing changed |
| **UMIP off** (the `bts r9, 11` in `begin` skipped) | `sgdt`/`sidt`/`sldt`/`str`/`smsw`, register and memory forms (61 in thin.json, mostly `#GP` before) all run, once the memory forms have a real address to write to | yes | nothing changed |
| **OSXSAVE with all states** (XCR0 widened from 7 to `0xE7`: x87/SSE/AVX plus AVX-512 opmask/ZMM_Hi256/Hi16_ZMM) | **the machine does not reach the shell at all.** The very first program entry after boot ends the QEMU process outright - not a fault this design catches and answers, a dead VM. Matches the design note's own warning, word for word: `ring.S`'s 1024-byte context "does not have room for" more than x87/SSE/AVX. Did not chase which exact instruction inside `enter`'s `xsetbv`/`load`'s `xrstor`/`leave`'s `xsave` is the one that overruns, since either way turning this switch on by itself, with nothing else changed, takes the whole box down immediately | no | a crash, not a quiet one: this switch cannot go on without first growing the context past 1024 bytes |
| **SCE on**, STAR/LSTAR/CSTAR/SFMASK left exactly as the firmware set them (OVMF never programs them, so effectively all 0) | **exactly what happens, from QEMU's own interrupt log (`-d int`), since `syscall` itself never shows as a vector there** (it does not go through the IDT): a plain `syscall` (`#UD` before) in ring 3 is taken. The very next event in the log is `v=0e` (`#PF`) at `CS:RIP = 0000:0000000000000000` - `LSTAR` is 0, so that is exactly where `syscall` sent it - **with `RSP` still the process's own ring-3 stack pointer, unchanged**: `syscall` never switches stacks, precisely the risk `ring.S`'s own comment already names ("it would enter ring 0 at an address of the firmware, on the stack of ring 3"). Fetching an instruction at address 0 faults (`#PF`); delivering that fault faults again (`v=08`, `#DF`, the very next event); the machine does not come back - QEMU's own process ends (a triple fault), confirmed independently from the Python side ("the machine has ended") | no | total: one `syscall` from any ring-3 program takes the whole box down, not quietly - a guaranteed crash, before BOSS or the disk could even be compared |

**Read together with `CLASSES.md`'s own "Class 3" table**, which already named every one of these
switches and, for five of the seven, already said in one line why each is off: this pass is that
table turned into a live answer instead of a comment, for the five it could actually test in TCG.
