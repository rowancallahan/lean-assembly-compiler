# STRICT_SPEED: cold `lake build` back to green (2026-12-06)

Branch keep_round1_strict-speed, on keep_round1_frontnarrow @ 7e371ee. Behaviour is unchanged: modules were split and
imports reordered, no theorem statements changed, and one proof (`num_C`) is now checked in chunks.

## Cause
- On frontnarrow the LaySound* proofs cost only ~23 CPU-s and are leaves (no module imports them), so they are not the
  slowdown. The real costs are the larger generated SrcLink/Cert checks for C's bigger text (Chk35 +104 s, Defs54 +85 s,
  Chk12 +58 s, ...; about +240 CPU-s in total).
- The cold build's critical path ends in a serial RISC-V chain: Spec.Riscv → Steps.Regs (127 s) → Step → GenRegs →
  GenTac → GenALU → GenBranch → GenMem → Enc → … → SelfLink → **SelfC (130–143 s)** → RunsTopO → REVIEW. So every
  extra CPU-s that runs before it pushes out the end of the build.

## Changes
- `Nano/Main/SelfCK.lean`: SelfC's four `decide +kernel` checks on C's text and `hsrc_C` are moved here (same names,
  same namespace). It needs no RISC-V module; SelfC imports it. `num_C` is checked in 8 chunks of defs. The single
  check peaked at 12.8 GB; the module now peaks at 5.5 GB (noNil_C), and the
  single version could be OOM-killed when it ran together with Cert.Defs54 (13.0 GB peak) on a 15 GB machine. SelfCK
  imports Cert.All so that it runs after Defs54.
- `Steps/Regs` → `RegsDef` (definitions, `xval_insert_tac`) + `RegsX1..4` (the 31 `xval_insert_xk`, built in parallel)
  + `Regs` (collects them; `xval_xset`, `xset_get_other`, `xset_contains`). This part of the chain drops from 127 s to ~36 s.
- `Steps/GenEnc` (the encodings `encR_eq encI_eq encSh_eq encU_eq encU`, tactics `enc_bit1 enc_bits genc`) is split
  from GenALU. GenALU, GenBranch, GenMem and GenMul now import only GenEnc and build in parallel (~81 s → ~35 s on the chain).

## Measurements (4 cores, 15 GB; root `lake build`, ../deps prebuilt, `.lake/build` removed; runs interleaved)
| run | green 0d0a1533 | before 7e371ee | after |
|---|---|---|---|
| 1 | 1162 s | 1232 s | 1142 s |
| 2 | 1118 s | 1159 s | 1105 s |
| 3 | 1083 s | 1184 s | 1149 s |
| 4 |   |   | 1045 s |
| mean | **1121 s** | **1191 s** | **1110 s** |
| wall / CPU-s | 0.279 | 0.279 | 0.262 |

Measure only after a first build in the workspace: the first build of a fresh workspace (Sail package checkout)
scheduled Spec.Riscv at ~830 s and took ~1280 s for both green and frontnarrow.
After the change the build is near CPU-bound (CPU-s / 4). Its last chain is Nano.Run.JArm* → Main.NativeRelease, not SelfC.
