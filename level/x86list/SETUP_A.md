<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A: the box as it runs today, read out of a running machine

Built `sandbox.efi` at nano's pinned commit cdec48c6 (the commit `sandbox/build.sh` demands), booted in QEMU 8.2 (`-cpu max`, the same as the sandbox's own tests), ran a program `SPIN` (`jmp $`, no rights) in ring 3, and read the processor through the QEMU monitor (`info registers`, `xp`) while it spins. Not from `ring.S`'s source: from the machine.

## The switches
| | value | meaning |
|---|---|---|
| CR0 | `0x80010033` | PE, MP, ET, NE, WP, PG. **EM=0, TS=0**: x87/MMX/SSE/AVX are not a fault in ring 3 today (unlike `level/BYHAND.md`'s EM=1 plan for the new design) |
| CR4 | `0x00340e64` | bits 2 TSD, 5 PAE, 6 MCE, 9 OSFXSR, 10 OSXMMEXCPT, 11 UMIP, 18 OSXSAVE, 20 SMEP, 21 SMAP. Off: VME, PVI, DE, PSE, PGE, PCIDE, OSXSAVE's sibling VMXE/SMXE, FSGSBASE, CET (23), PKE, CR4.LA57 |
| EFER | `0x0d00` | bits 8 LME, 10 LMA (from the firmware, kept), 11 NXE (set by `ring.S`). **SCE=0**: `syscall` is not an instruction |
| CR3 | `0x6b140000` | page tables (not read further here) |
| CR2 | `0` | no fault has happened in this run |
| DR0-3 | `0` | DR6 `0xffff0ff0` (the reset value) | DR7 `0x400`: no breakpoints armed, and bits that disable the legacy breakpoint-length decoding |
| CS | `0x0023` | index 4, RPL 3, 64-bit code, D/R |
| SS,DS,ES,FS,GS | `0x001b` | index 3, RPL 3, data, writable, accessed |
| LDT | selector `0000` | no local table (`lldt 0`); the GDT still carries an (unused) LDT-type descriptor at another index |
| TR | `0x0028` | index 5, the task state; base `0x7e008100`, **limit `0x67` = 103** (one past the last byte, 104 bytes: the minimum TSS64, no I/O bitmap) |
| GDT | base `0x7e008000`, limit `0x37` | 7 entries: null, (an LDT-type entry, unused), ring-3 data (0x1B), ring-3 code (0x23), the TSS (0x28, two entries as a TSS64 descriptor takes) |
| IDT | base `0x7e009000`, limit `0xfff` | 4096 bytes = 256 gates * 16 bytes, all 256 present |
| TSS.RSP0 | `0x7e021000` | the ring-0 stack on a trap (`S` in the comments) |
| TSS I/O map base | `0x0068` = 104 | **equal to the TSS limit + 1**: the bitmap would start past the segment, so there is no I/O permission bitmap at all — every `in`/`out`/`ins`/`outs` from ring 3 faults (13), whatever port |
| gate 128 | `type_attr = 0xee` | present, 64-bit interrupt gate, **DPL = 3**: ring 3 may call it (`int 0x80`) |
| gates 0, 2, 8, 13, 18, 127, 129 (sampled) | `type_attr = 0x8e` | present, interrupt gate, **DPL = 0**: `int n` with these from ring 3 faults 13 before reaching the gate |
| info mem (QEMU) | `0x7e000000-0x7e200000 -rw` (supervisor only, 2 MiB: BOSS); `0x80000000-0x80200000 ur-` (code); `0x81000000-0x81200000 ur-` (input); `0x82000000-0x83000000 urw` (output); `0x88000000-0x8ac00000 urw` (work) | matches the four areas and BOSS of SANDBOX.md exactly; no fifth mapping was seen |

Confirms by reading, not by source: no I/O ports, only gate 128 open to ring 3, x87/SSE/AVX allowed (needed by nano's own `vmovq`), `syscall`/`sysenter` off, SMEP/SMAP/UMIP/TSD on, the four areas plus BOSS are the whole address space ring 3's tables can reach.

Not yet read from the machine: page-table entries for the four areas bit by bit (NX, U/S, R/W of each; `info mem`'s letters already agree with the four areas, this is the lower-level check); segment "accessed" bits; the actual byte layout of `ring.S`'s gate stubs (sampled 2 as interrupt gates landing in the 16-byte stub table at BOOT+0x4000, matches `ring.S`'s comment).

## B (`level/`)
Not run: `level/way.S` is a design, not part of `sandbox.efi`; `level/run.py`'s 132 pieces run under `level/load.S`, a harness of their own, not the booted sandbox. To be read the same way once that harness is built here.

## Next
The 995 Intel mnemonics (`intel_toc.tsv`, `intel_mnemonics.txt`, by `extract_intel.py` from the SDM, order number 325462, fetched and read this session) are not yet put into the seven classes, and AMD's own instructions (SVM, `rdpru`, `invlpgb`, `clzero`, `monitorx`/`mwaitx`, `skinit`) are not in Intel's manual and need AMD's APM. No QEMU program has been run against them yet but `SPIN`.
