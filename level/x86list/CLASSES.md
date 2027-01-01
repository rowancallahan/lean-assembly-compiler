<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 3: classes 5, 4 and 3, by name, in A

All seen in QEMU (`-cpu max`, nano's own cdec48c6 build), except where marked. **Correction from the coordinator, right**: "#UD in QEMU" is only evidence about QEMU, not about a real chip, unless QEMU's TCG decoder actually implements the instruction — two columns below say which. "known name" means `objdump`'s own disassembler (binutils, a different decoder from QEMU's TCG) names the opcode; that's evidence the encoding is real, not evidence of what TCG or a real CPU does with it.

## Class 5: own way up
| name | seen in QEMU | TCG implements it? | for the real machine (manual, switch) |
|---|---|---|---|
| syscall | fault (`syscall_`, existing suite) | yes (it's the fault path itself) | EFER.SCE=0 is enough, confirmed |
| sysenter | fault (`sysent`) | yes | SYSENTER_CS=0 is enough, confirmed |
| eretu/erets | not tried | **believed no** (FRED is new; no CPUID bit seen with `-cpu max`) | needs FRED's own CR4/MSR enable, which `ring.S` never sets; **believed** closed, not fired on real hardware |
| uiret/senduipi | not tried | **believed no** (no UINTR CPUID bit with `-cpu max`) | needs `IA32_UINTR_*` MSRs, untouched by `ring.S`; **believed** closed |
| enclu | #UD (`probes/c5_enclu.S`) | **no** (TCG has no SGX) — known name (`objdump` names it) | SGX needs its own firmware enablement this box never does; **believed** closed on real hardware too, SDM 3-289's family |
| vmcall/vmfunc | #UD (`c5_vmcall.S`/`c5_vmfunc.S`) | **yes**, TCG does fault these outside VMX root correctly | not in VMX root (no VMXON here) — holds on real hardware the same way, **unless LeanBox itself runs under a hypervisor**: then `vmcall`/`vmmcall` leave to *that* host instead of faulting, one line as asked, a deployment question not a `ring.S` one |
| getsec | #UD (`c5_getsec.S`) | **believed no** (TCG has no SMX) — known name | SMX off; **believed** closed, not fired on real hardware |
| xbegin | **succeeds**, `status 85` (`c5_xbegin.S`) | **no** — the coordinator's correction: TCG's `xbegin` always aborts/falls through, so this result says nothing about real RTM | On real hardware `xbegin` needs no privilege at all, and SDM Vol 1 16.3.4 says a fault inside the transaction is suppressed, not delivered — **confirmed on real silicon this session, outside the box**: 1000/1000 forbidden reads abort with no signal on this container's own Xeon (see `MANUAL_QUESTIONS.md`). Seen on real silicon, in user space; not run inside LeanBox itself (`ring.S` would need its own change to reach a real chip's RTM, which this session did not attempt) |
| vmmcall, clzero, monitorx, mwaitx, rdpru, invlpgb, skinit (AMD) | all #UD (`c5_*.S`) | **no**: TCG has none of AMD's SVM/`clzero`/`monitorx`/`mwaitx`/`rdpru`/`invlpgb`/`skinit` — all are known names to `objdump`, confirmed, none run by QEMU's decoder | The coordinator is right that `clzero` and `monitorx`/`mwaitx` run in ring 3 on real AMD silicon (believed, APM unreachable this session, not routed around); `rdpru`'s CR4.TSD gating and `invlpgb`'s privilege are **not confirmed**, see `MANUAL_QUESTIONS.md` |
| umwait/tpause/mwaitx | not fired (class 7 by the first message, not 5) | tpause/umwait: **believed no** (no WAITPKG CPUID with `-cpu max`, not confirmed); mwaitx: no, AMD, see above | Does **not** let a program outrun the timer: SDM 4-729's own `Operation` section — an external interrupt always exits the wait, IF or no IF. See `MANUAL_QUESTIONS.md` for `IA32_UMWAIT_CONTROL`'s own inconsistency in the manual (prose says 0 = no cap, the pseudocode two lines down computes a cap of 0) |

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

## Class 6: only tells something

One line each, the value a program actually sees in the box, and whether `ring.S` sets it or it
comes from the firmware/hardware directly. All confirmed empirically, either from `thin.json`'s
own run (`run_thin.json`) or a small probe fired the same way.

| name | value seen in ring 3 | set by `ring.S`, or the firmware/hardware? |
|---|---|---|
| `rdpid` | the real TSC_AUX (ran clean on every GPR target tried, `thin.json`) | not written by `ring.S` at all — whatever the firmware/QEMU leaves in `IA32_TSC_AUX`, unset by us, so it is the same for every program; not a per-program secret |
| `xgetbv` (ecx=0) | `0x7` in `eax` (confirmed by probe: `status 7`) | `ring.S`'s own `xsetbv eax=7` on every entry (`enter`) — tells a program exactly what `ring.S` already documents, nothing new |
| `cpuid` (eax=0) | a real vendor/max-leaf answer (confirmed a probe gets a real value back, not a fixed fake one) | the firmware/QEMU's own CPUID, untouched by `ring.S` — a program learns the real (virtual) CPU's identity, same for every program |
| `lar`/`lsl` | ran clean on every selector tried in `thin.json` (`cs`/`ss`'s own selectors — no other selectors in the fixed-register harness yet, see step 3) | tells a program a segment descriptor's access rights/limit exist and are readable — not set by `ring.S`, architectural |
| `verr`/`verw` | ran clean, ZF set/cleared per whether the fixed selector (`ebx`'s value at the time) is valid for read/write — both directions seen in `thin.json` | architectural, not `ring.S`'s doing |
| `mov r, Sreg` | `ss` reads back `0x1B`, `cs` reads back `0x23` (confirmed by probe: `status 27`, `status 35` — exactly `SETUP_A.md`'s documented selectors) | `ring.S`'s `enter` sets these unconditionally every time; a program can only ever see the one fixed pair |
| `sldt`/`str`/`sgdt`/`sidt`/`smsw` | **refused outright** ("a forbidden instruction or address") | `CR4.UMIP`, conditionally on in `begin` — turns what the architecture calls harmless ("only tells something") into a fault; this is the one name in this class that the box actively hides rather than letting through |
| `rdrand`/`rdseed` | ran clean on every GPR target in `thin.json` | architectural, hardware RNG — **a program that must be repeatable cannot rely on this being deterministic**, noted for anyone building a proof that assumes determinism |

**Correction (the coordinator's memory was right, mine was wrong):** `tpause`/`umwait`/`umonitor`
ran in `thin.json` (QEMU/TCG implements at least the decode). SDM Vol 2B's own `TPAUSE` entry
("Exceptions (All Operating Modes)", page 4-730, right after its `Operation` section) reads
verbatim:
```
#GP(0)   If src[31:1] != 0.
         If CR4.TSD = 1 and CPL != 0.
#UD      If CPUID.07H.00H:ECX.WAITPKG[5]=0.
```
`UMWAIT`'s entry (same heading, page 4-743) reads the identical two `#GP(0)` lines, `#UD` the
same. So both **are** gated by `CR4.TSD`, exactly like `RDTSC`: with `TSD=1` and `CPL≠0` (ring
3, as this box always runs), both instructions `#GP(0)` outright, not merely a coarser clock.
`ring.S` (`begin`, line 48) does set `CR4.TSD`: `or r9d, 0x40624` — bit 2 is `0x4`, so `TSD=1`
on every entry to ring 3, beside `PAE`(0x20), `OSFXSR`(0x200), `OSXMMEXCPT`(0x400), `OSXSAVE`
(0x40000). And this IS enforced for `rdtsc`/`rdtscp`: both show `stopped: a forbidden
instruction or address` in `run_thin.json` (keys `0f31`, `0f01f9`) — the box really does refuse
the time. **But `tpause`/`umwait`/`umonitor` do not get the same refusal**: all eight candidates
(`660faef0`/`660faef1` tpause eax/ecx, `f20faef0`/`f20faef1` umwait eax/ecx, `f30faef0`/
`f30faef1`/`f3480faef0`/`f3480faef1` umonitor) show `status 1` — ran clean, no `#GP`, no `#UD` —
in the box's own real run, not a belief about silicon this session lacks. Since `status 1` (not
"no such instruction") rules out `#UD` too, `CPUID.07H.00H:ECX.WAITPKG[5]` reads as 1 on this
box's (QEMU/TCG) virtual CPU, and TCG simply does not implement the `CR4.TSD`+`CPL≠0` check for
these three opcodes — the same gap that already showed up with `rdfsbase`/`lock` (`NOT_IN_TCG.md`),
just a missing *check* this time rather than a missing *decode*. So on the box as it actually
runs, a ring-3 program has a working, undocumented timing oracle through `TPAUSE`/`UMWAIT`'s
carry flag (clear on timeout, set if woken early by a monitored store or interrupt) even though
`ring.S` believes it has closed every clock with `CR4.TSD`. On real silicon with `waitpkg` this
would `#GP(0)` per the manual, so the gap is QEMU's, not `ring.S`'s reasoning — but the box is
shipped running on QEMU, so it is a real gap in THIS sandbox, not a hypothetical about other
hardware. The carry flag itself is a coarse clock in disguise for a program that controls its own
deadline in `EDX:EAX` — "more or less than N TSC ticks passed" — exactly the kind of channel
`SANDBOX.md` already excludes from its promises in general (time is not hidden), but here the
*specific* mechanism `ring.S` uses to hide it (`CR4.TSD`) is the one thing that does not work for
these two instructions, on this runtime.

The 14 `0F AE` `(bad)` results that `thin.json` ran (`f1` through `ff`, except `f0`/`f8`): these
are `mfence`/`sfence` with an `rm` value other than the canonical one — both instructions ignore
`rm` architecturally (any `mod=11` encoding with `/reg`=6 or 7 means the same fence), so objdump
calling them `(bad)` is a naming quirk, not a real distinct instruction; running clean is correct
and harmless.

B (`level/`) not run this step — last, as asked.
