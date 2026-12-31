<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The owner's wish: turn off what nothing needs

Two things checked directly, not guessed: **nano's own output** — every program this build actually produces (`sandbox/build.sh`'s and `nano/build.sh`'s `.x86` files, all of them, `sbx/s/*.x86` and `sbx/w/*.x86`), disassembled and reduced to its set of mnemonics: **`add and cmp imul jae jb je jmp jne lea mov movzx or shl shr sub vmovq xor`** — eighteen names, one of them (`vmovq`) an AVX instruction (division, as `level/BETWEEN.md` already says), nothing else from SSE/AVX/AVX-512, no `cpuid`, no `rdtsc`, no string ops, no far anything. **Kraken's own model** (`/home/user/deps/kraken/Kraken/X64/Syntax.lean`, `Operation`/`AvxOperation`): a wider, but still bounded, set — the usual integer ops, `movs`/`stos` (string forms), and on the AVX side `movups`/`movaps`/`movdqu`/`movdqa`/`paddd`/`pshufb`/`pshufd`/`palignr`/`pblendw`, the VEX forms `vmovdqu`/`vmovIn`/`vmovOut`/`vmovq`/`vzeroupper`, the SHA extension (`sha256rnds2`/`msg1`/`msg2`), and four **AVX-512** instructions with `zmm` operands (`vmovdqu32`/`vmovdqa32`/`vpaddd`/`vprord`/`vpsrld`/`vpternlogd`). **Kraken can reason about AVX-512 and SHA; nano's compiled programs do not use either.** "Used by ordinary gcc -O2 x86-64" is not something this session measured (would need a corpus); by general knowledge, plain `-O2` with no `-march` targets the x86-64 baseline (SSE2 only) and uses none of AVX/AVX-512/BMI/UMIP-sensitive paths unless the source calls them directly — noted as **believed, not measured**, flag it if it matters enough to check properly.

| switch | used by nano's output? | used by Kraken's model? | used by plain gcc -O2? (believed) | PROPOSAL |
|---|---|---|---|---|
| EFER.SCE (syscall) | no | no | no | off, stays (already off) |
| SYSENTER_CS (sysenter) | no | no | no | off, stays (already off) |
| CR4.PCIDE | no | no | no | off, stays (already off) |
| CR4.PGE (global pages) | no | no | no | off, stays (already off) |
| XCR0 bits 0-2 (x87/SSE/AVX) | **yes** (`vmovq`) | yes (AVX ops, SHA) | yes (SSE2 baseline) | **on, stays** — the owner's own decision already, nano divides with it |
| XCR0 bits 5-7 (AVX-512: opmask/zmm_hi256/hi16_zmm) | **no** | yes (Kraken can model it) | no, not by default | off (already off: `xsetbv` only ever sends `eax=7`) — Kraken's ability to *reason about* AVX-512 is not a reason to let a ring-3 program *use* it; propose it stays off unless something nano actually emits needs it |
| AMX (XCR0 17-18 + CR4-adjacent enable) | no | no | no | off, stays |
| CR4.UMIP | no (`sgdt`/`sidt`/etc. not in any list above) | no | no, rare | **on where the chip has it** (already conditional on CPUID in `begin`) — closes a class-6 leak for free |
| CR4.SMEP | no | no | n/a (kernel-side concept) | **on where the chip has it** (already conditional) — step 1's whole point: without it, a mistake elsewhere is silent |
| CR4.SMAP | no | no | n/a | **on where the chip has it** (already conditional), same reasoning |
| CR4.CET (shadow stack) | no | no | only if compiled with `-fcf-protection`, not nano's output | off, stays — `begin` already refuses outright if it sees CET on, not merely "doesn't enable" |
| CR4.PKE (protection keys) | no | no | no, needs explicit `pkey_mkey`-style calls | off, stays (already off) |
| CR4.FSGSBASE | no | no | rarely (TLS access in some runtimes, not nano's) | off, stays (already off) |
| CR4.TSD (no `rdtsc`/`rdtscp` in ring 3) | no | no | yes, commonly (timing, PRNG seeding) in general code, not nano's | **stays on** (closes the clock leak; nothing nano needs breaks) |
| CR4.PCE (`rdpmc` in ring 3) | no | no | no | off, stays (already off) |
| CPUID faulting (vendor MSR, not a standard SDM feature as far as this session's copy of the manual shows - **believed**, needs checking on real hardware whether this chip has it at all) | no (`cpuid` is in no list above, confirmed not in nano's own mnemonics either) | no | yes, commonly, but only once at process start, never per-request | **propose on, where the chip has it** — nothing in this box calls `cpuid` itself at ring 3; test for the feature bit first, since enabling via an unsupported path (or writing an unknown MSR) faults |
| IA32_TSX_CTRL (disables TSX, where it exists) | no | no | depends on compiler/library (rare without explicit use) | **propose off (i.e. disable TSX)**, if the switch exists on the target chip: step 3's finding (confirmed on real hardware, not just the manual) is that TSX lets a ring-3 program get an abort/no-abort answer about memory it may not touch, with no trap, no data read or written, but also no clock change SANDBOX.md promises anything about (so no broken promise, still a smaller promise than "every forbidden access stops the program") |
| IA32_UMWAIT_CONTROL / WAITPKG | no | no | no | moot if TPAUSE/UMWAIT CPUID bit is absent (as on this session's sandbox hardware); where present, propose capping it (non-zero MSR value) rather than leaving the manual's own "0 = no maximum" ambiguity unresolved |
| SGX enablement | no | no | no | off, stays (never enabled; `begin` has no path to it at all) |
| UINTR enablement | no | no | no | off, stays |

**Change made: none** — this is the table for the x86 session (me) itself to act on; no file outside `level/x86list/` was touched.
