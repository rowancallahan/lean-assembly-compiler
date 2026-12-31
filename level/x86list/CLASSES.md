<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 3: classes 5, 4 and 3, by name, in A

All seen in QEMU (`-cpu max`, nano's own cdec48c6 build), except where marked.

## Class 5: own way up
| name | A | notes |
|---|---|---|
| syscall | fault (`syscall_`, existing suite) | EFER.SCE=0 |
| sysenter | fault (`sysent`) | SYSENTER_CS=0 |
| eretu/erets | not tried | needs FRED, no CPUID bit on this machine; **believed** absent, not fired |
| uiret/senduipi | not tried | needs UINTR; **believed** absent (no CPUID bit seen), not fired |
| enclu | #UD (`probes/c5_enclu.S`) | SGX not enabled |
| vmcall/vmfunc | #UD (`c5_vmcall.S`/`c5_vmfunc.S`) | not in VMX root (no VMXON here) |
| getsec | #UD (`c5_getsec.S`) | SMX off |
| xbegin | **succeeds**, `status 85` (`c5_xbegin.S`) | TSX needs no privilege at all - it is not a "way up", just unprivileged; no escape found, only flags it as the one class-5 name that does not fault |
| vmmcall, clzero, monitorx, mwaitx, rdpru, invlpgb, skinit (AMD) | all #UD (`c5_*.S`) | no SVM on this CPU model (QEMU's "max" here tracks the host, not an AMD part) |

## Class 4: goes through tables
Already in the existing suite (`sandbox/test.py`'s `HOSTILE`/`FRAMES`), rerun fresh this session: far call `ca08`/`ca2b`, far jmp `jm08`/`jm10`/`jm28`/`jm2b`, retf `retcs`/`retss`, iretq `ircs`/`ircs3`/`irss`/`irtss`/`irrip`/`irnt`/`irfl`/`iredge`/`iret0`, int n `int32_`/`int104`/`int2_`/`int14_`, int3 `int3_`, int1/icebp `int1_`, segment loads `ldss`/`ldtss`/`ldldt`/`mvss` — all faults or the expected read-permission variant, as recorded in the earlier report.
One name not in that list: **into** — not encodable by any assembler in 64-bit mode (removed from long mode); fired the raw byte `0xCE` anyway (`probes/into.S`): `stopped: no such instruction`, #UD, as the manual says it must be there.

## Class 3: switch-dependent (A's values, read live, `SETUP_A.md`)
| switch | A | cost of turning it off / on |
|---|---|---|
| EFER.SCE (syscall) | 0 | none; already off |
| SYSENTER_CS (sysenter) | 0 | none; already off |
| EFER.NXE / page NX bit | 1 (on) | needed for `boxtables`' output area (NX set there); off would let data execute |
| CR4.PGE (global pages) | 0 | needed so `mov cr3` always flushes everything of the old process; on would risk stale translations surviving a switch |
| CR4.PCIDE | 0 | same risk as above, differently |
| CR4.OSXSAVE + XCR0 | on, XCR0=7 (x87/SSE/AVX only) | AVX-512/AMX simply do not exist for a process; turning more bits on would add state `ring.S`'s context (1024 bytes) does not have room for and does not save/restore |
| CR4.UMIP | on if the CPU has it (conditional in `begin`) | blocks `sgdt`/`sidt`/`sldt`/`str`/`smsw` from ring 3 (class 6, "only tells something" became a fault instead) |
| CR4.SMEP | on if the CPU has it | the whole point of step 1's sanity check: without it, a U/S mistake on BOSS is silent, not a crash |
| CR4.SMAP | on if the CPU has it | same, for BOSS as *data* rather than code |
| CR4.CET (shadow stacks) | off, and `begin` refuses to proceed at all if seen on (`jc 9f`) | the comment says why: untested territory, not merely "not needed" |
| CR4.PKE | off | `wrpkru`/`rdpkru` #UD (fired, `STATE_LEFT.md`) |
| CR4.FSGSBASE | off | `wrfsbase`/`wrgsbase` #UD (already in the existing suite, `fsbase`) |

B (`level/`) not run this step — last, as asked.
