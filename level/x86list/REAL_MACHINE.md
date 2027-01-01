<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Step 3, for the owner's T480 (Kaby Lake R, i5-8250U / i7-8650U, family 6 model 0x8E): what the emulator cannot answer

No bootable image yet - this is the list, so one image can run all of it later. Everything here
is from memory (this session, like the rest of `level/`, could not reach Intel's manual: the
network refuses its hosts) and from what this QEMU/TCG container's own runs already show; every
line needs checking against the real chip, and the plan below is built so the chip checks most of
itself, rather than trust memory past the first step.

## 0. Read the chip's own cpuid first, before guessing at anything else

`cpuid` itself already runs clean in ring 3 in this box (`thin.json`: `0fa2`, `status 1`) - so the
very first thing the test image should do, in ring 3, is leaf 0 (max leaf), leaf 1 (ECX/EDX),
leaf 7 sub-leaf 0 (EBX/ECX/EDX), leaf 7 sub-leaf 1 (EAX/EBX), leaf 0xD sub-leaf 0 (supported XCR0,
EAX:EDX), leaf 0x80000001 and 0x80000007/0x80000008 (AMD-shaped leaves, expected empty on Intel),
and print all of it out. That one readout answers most of the "does this chip have X" questions
below directly, from the silicon, instead of from memory - do that before running a single one of
the probes, and compare against what follows only to catch a genuine surprise.

## 1. The 283 names this container's QEMU/TCG cannot decode at all (thin.json, step 4)

Recomputed from `thin.json` + `run_thin.json.xz` directly (288 in `NOT_IN_TCG.md`'s own count;
283 gap + 5 explained here, a name or two apart from that file's 282 + 6 - not re-chased, the
method is the same: group by mnemonic, keep only where every candidate gave `#UD` in the box,
then try one representative under `qemu-x86_64` in user mode on this container's own host).
Grouped by what actually gates each family, with the cpuid bit the test image should check
(leaf.sub-leaf:register.bit, from memory) before trusting an expected `#UD`:

| family | names (representative, not all) | gate | expected on a Kaby Lake R, from memory |
|---|---|---|---|
| AMD SVM | `vmrun vmload vmsave vmmcall clgi stgi skinit invlpga mcommit monitorx mwaitx clzero rdpru pvalidate rmpadjust rmpquery rmpupdate vmgexit invlpgb tlbsync psmash` | AMD-only silicon | `#UD` unconditionally: this is an Intel chip |
| Intel VMX | `vmcall vmclear vmfunc vmlaunch vmptrld vmptrst vmread vmresume vmwrite vmxoff vmxon invept invvpid` | `CR4.VMXE` + VMXON first (1.5:ECX.5) | the chip has VT-x, but BOSS never sets `CR4.VMXE` or calls `vmxon`: `#UD` (not in VMX operation), not `#GP` |
| SGX | `encls enclu enclv getsec` | 7.0:EBX.2 (SGX), plus `getsec` needs `CR4.SMXE` | T480-class chips are commonly listed with SGX; `getsec` also needs SMX, usually off - check leaf 7 first, do not assume |
| AVX-512 (core, mask regs, VL/DQ/BW/CD, ERI) | `kaddb kandw kmovd knotq korw kshiftlb ktestw kunpckbw kxnorw vpblendmd vpconflictd vprorvd vpscatterdd vrangeps vrcp14ps vrndscaleps vscalefps vexpandps vfixupimmps vpopcntb vcvttps2uqq vexp2ps vrsqrt28ps` (`vexp2ps`/`vrsqrt28ps` are AVX512ER, Xeon Phi only, never on a client chip) | 7.0:ECX.16 (AVX512F is actually EBX bit 16) | Kaby Lake is Skylake-client without AVX-512 at all (AVX-512 only reached client silicon at Ice Lake/Rocket Lake): `#UD`, all of them |
| AVX512-BF16/FP16/VNNI, AMX | `vcvtneebf162ps tdpbf16ps tdpfp16ps tileloadd tilestored ldtilecfg sttilecfg vpdpbssd ...` | Sapphire Rapids-era leaves | absent: `#UD` |
| GFNI / vector SM3/SM4/SHA512 | `gf2p8affineqb gf2p8mulb vgf2p8affineqb vsha512msg1 vsm3msg1 vsm4key4 ...` | 7.0:ECX.8 (GFNI), Ice Lake+ for the vector forms | absent: `#UD` |
| VIA PadLock | `xsha1 xsha256 xstore-rng montmul xcrypt-cbc ...` | VIA/Zhaoxin silicon only | `#UD` unconditionally: this is an Intel chip |
| CET shadow stack | `clrssbsy rstorssp saveprevssp setssbsy wrssd wrssq wrussd wrussq` | 7.0:ECX.7 (CET_SS), Tiger Lake+ | absent: `#UD` |
| UINTR | `clui stui testui senduipi uiret` | 7.0:EDX.5, Sapphire Rapids+ | absent: `#UD` |
| Key Locker | `aesenc128kl loadiwkey encodekey128 ...` | 7.0:ECX.23, Tiger Lake+ | absent: `#UD` |
| RAO-INT | `aadd aand aor axor` | very new (2024+) | absent: `#UD` |
| CMPccXADD | `cmpbexadd ... cmpzxadd` | very new | absent: `#UD` |
| TDX | `tdcall seamcall seamops seamret erets eretu` | TDX module, server only | absent: `#UD` |
| new MSR-list/LKGS/PCONFIG/SERIALIZE/MOVDIR/PTWRITE/TSX-suspend | `rdmsrlist wrmsrlist urdmsr uwrmsr wrmsrns lkgs pconfig serialize movdiri movdir64b enqcmd enqcmds ptwrite xresldtrk xsusldtrk` | each 2019-2024-era, Tremont/Ice Lake-SP/Sierra Forest+ | absent on an 8th-gen chip: `#UD`, all of them |
| `xsaves`/`xsaves64`/`xsavec`/`xsavec64`/`xrstors`/`xrstors64` | - | `CR4.OSXSAVE` plus, for the `s` forms, `CPL=0` (supervisor state access) | **expect `#GP`, not `#UD`, in ring 3** - these exist on Kaby Lake (XSAVES family is Skylake-era); a `#UD` here on the real chip, unlike in this box, would itself be the finding worth reporting |
| PKU | `rdpkru wrpkru` | `CR4.PKE`; PKU reached client silicon only at Ice Lake | Kaby Lake R is client, pre-Ice Lake: expect absent, `#UD` - matches this box's own baseline (`#UD`) before the group-3 pass turned `CR4.PKE` on artificially; on the real chip turning that bit on should itself fault (`#GP`, reserved/unsupported), not enable the instructions |
| **likely a `thin.json` probe-encoding bug, not a real gap - re-check the bytes before trusting `#UD` here** | `vfmaddpd` and the whole FMA3 family, `vgatherdpd`/`vpgatherdd` and the AVX2/AVX-512 gather family, `vpermil2pd`/`vpermil2ps` (actually an AMD XOP mnemonic - absent on Intel is correct, left in for completeness), `vinsertf32x4`/`vinserti32x4`, `vplzcntd`, `stac`/`clac`/`invpcid`, `rsm`, `sysenter`/`sysexitd`/`sysexitq`, `monitor`/`mwait` | FMA3, AVX2, SMAP, PCID, MONITOR/MWAIT (SSE3) are all ordinary since Haswell or earlier | a Kaby Lake chip has every one of these; `#UD` in this box is almost certainly thin.json's own fixed encoding (e.g. the generator's one memory displacement, or a missing VEX/REX bit), not a feature absence - confirm with a corrected probe, separately from the rest of this list, before reporting any of these as "the real chip also lacks it" |
| legacy/noise | `int1 ud0 ud1 ud2 lock frstpm(287 {vex} xtest xend` | `ud0`/`ud1`/`ud2` are *meant* to `#UD`, always, by design - not a gap to explain; `lock`/`int1`/the two garbled entries are disassembly artifacts of a lone prefix byte or a partial decode, not real instructions; `xtest`/`xend` are RTM (base TSX) - see §3, expected present but disabled |

## 2. The items the coordinator named directly

- **`tpause`/`umwait` (WAITPKG, CPUID 7.0:ECX.5).** **Not `#GP` - `#UD`, per the manual's own
  rule already quoted in `CLASSES.md`** ("`#UD` If `CPUID.07H.00H:ECX.WAITPKG[5]=0`"), *if* the
  T480 lacks WAITPKG. And it is very likely to: WAITPKG reached Intel silicon at Tremont/Ice Lake,
  after Kaby Lake. Telling evidence from this box itself: `tpause`/`umwait` give `status 1` here
  (`thin.json`: `660faef0`, `f20faef0`) - **this container's own CPU has WAITPKG**, which the real
  T480 should not. Read leaf 7 ECX bit 5 first (§0); if it is 0, expect `#UD`, not `#GP`.
- **`rdpmc` with `CR4.PCE=0`.** This is exactly what step 3's slow pass could not answer (no PMU
  in TCG without KVM): the real chip should give `#GP` (documented, already this box's own
  baseline result: `thin.json` `0f33`, "a forbidden instruction"), and with `CR4.PCE=1` it should
  either read a real counter (`status 1`) or `#GP` if the requested counter index does not exist -
  the one group-3 answer that genuinely needs real hardware, now available.
- **Far call.** A's own finding (this step 3's correction, `STEP3.md`): blocked by SMAP, not the
  GDT - the return-frame push is classified as a supervisor write, and SMAP blocks it. That is an
  architectural rule, not a TCG quirk, so the real chip should show the same fault (`CR2` eight
  bytes below `rsp`, error code `P=1,W=1,U=0`) - worth confirming directly rather than assumed,
  since a silicon errata difference is exactly the kind of thing this step exists to catch.
- **`cpuid` faulting.** `ring.S` already names the two models it trusts for this, **0x8E and
  0x9E** (`MSR_PLATFORM_INFO` bit 31, then `MISC_FEATURE_ENABLES` bit 0) - the T480's model 0x8E
  is one of the two it already claims to know. So this is the one place `ring.S` itself already
  asserts a fact about this exact chip: worth being the first thing actually confirmed on real
  hardware, since everything else here only assumes a model family, not this one specifically.
- **TSX switch.** Kaby Lake R is one of the chips affected by the TSX erratum that got the
  `TSX_CTRL` MSR (0x122) via microcode, which `ring.S`'s own `begin` already checks for and uses
  to disable transactions. So: base RTM (`xbegin`/`xend`/`xtest`) should exist at the instruction
  level, but every transaction should abort at once (by design, via `TSX_CTRL`) - `xtest` clean
  but always "not in a transaction", `xend` without a matching `xbegin` faulting as documented,
  never a working transaction. If instead `xtest`/`xend` `#UD` outright, that would mean this
  particular chip's microcode removed RTM entirely rather than just force-aborting it - a genuine
  difference from what `ring.S` assumes, worth its own line in the report.
- **UMIP.** Believed absent on Kaby Lake R (UMIP reached client silicon mainly from Ice Lake on;
  some later microcode added it to a few Skylake-family SKUs, not confirmed for this one) - read
  leaf 7 ECX bit 2 directly (§0) rather than trust this. `ring.S`'s own `begin` already turns it
  on *only if the chip has it* (conditional on this exact bit), so whichever way it goes, the
  sandbox's own behaviour on the real chip needs no separate patch to match - only the test's
  prediction of which branch `begin` takes needs to be right.

## 3. Building the one bootable image, later

Same shape as `sandbox/sweep/run_opsweep.py` + `quiet_check.py`: one program per probe (register
wrapper corrected the way step 3's slow pass had to be - `ecx`/`edx` zeroed for `rdpkru`/`wrpkru`,
a real address in `rbx` for memory forms), batches through the existing shell, BOSS-hash and
control-register snapshot around each batch. The cpuid readout of §0 as program zero, printed
first, so the report says which branch of this table the chip actually took before showing the
rest.
