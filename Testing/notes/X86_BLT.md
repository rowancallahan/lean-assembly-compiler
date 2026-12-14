# X86_BLT: the x86-64 route accepts `blt` (signed `<`)

Branch keep_round1_x86blt, base keep_round1_final-green @ f19456fe.

## The problem
Gen emits `blt a, b, +2; jal 0, else` for `if a + 2^63 < b + 2^63 then … else …`. The J → x86-64 translator had no case
for kind 15: `e140` gave length 0, so `e124` returned 0 bytes, and the proof side had `xok_blt : xok (.blt …) → False`.

## The change
Kind 15 is one more conditional branch, the same block as `bltu`: `cmp r64(a), r64(b); jl rel32` (9 bytes), or
`cmp r64(a), 0; jl rel32` (13 bytes) when b is x0. No new block form and no new `X86Sem` field: `br` / `br0` take one
more condition code.

| layer | file | what |
|---|---|---|
| translator (nano) | X86K/JX86.lean | `e140`: the branch length for kinds 9..12 and 15 (the test `k < 13` became `k < 16`, after the `jal` / `jalr` cases); `e141`: the branch block is the last case (kinds 9..12, 15); `e128`: kind 15 → condition 12 (`jl`, `0F 8C`) |
| block facts | X86K/XSem.lean | `condX 12 a b` := `(a + 2^63).toNat < (b + 2^63).toNat` (the text of J's `blt` step, Nano/Run/Call.lean); `br`, `br0`: `c = 12` allowed |
| J step | X86K/XStep.lean, XLaws.lean | `xok_br`, `xb_br`, `step_br`: kind 15; `xok_blt` removed; `stepX`'s `.blt` case is `step_br` |
| Kraken | X86K/KDec.lean | `dec_jcc`: condition 12 (the decoder already reads all 16 conditions) |
| Kraken | X86K/KInst.lean | `lt_sub`: after `cmp x, y`, SF ≠ OF = the biased unsigned compare; `i_cmp` / `i_cmpI` state it as a third flag fact; `i_jcc`: condition 12 |
| Kraken | X86K/KBlk.lean, KDiv.lean | `cond_cmp` (one more hypothesis), `kBr`, `kBr0`; KDiv's two callers pass it |

`Testing/x86/Spec/X86/Kraken.lean` is not changed: `x86Decode` accepts `0F 80..8F` and `x86Cond 12 = .l`.
No file under Spec/, no model, no headline statement changed. Shared files (JArm.lean, NatEnc.lean) are not changed.
No sorry / admit / native_decide / axiom.

## Generated files
JX86.lean is the input of `native_x86/build_jx86.py`; its outputs (`jx86_input.txt`, `self_X.lean`, `self_X_input.txt`)
are git-ignored and rebuilt by `test_jx86.sh`. No row of generated.sha256 changed (`generated.py --check`: 222 as
recorded); no `:out` change.

## Tests
* `test_jx86.sh` now also runs `native_arm/edge_blt/{slt,minmax}.lean` (17 programs × 5 inputs, RISC-V = translated
  x86-64). `slt.lean` translated: 2 × `cmp %rcx,%rax; jl`; its example input gives the expected `30 31 30 31 30 62`.
* Translator fixpoint: 173693 bytes. self_X fixpoint (N_x86): 1341282 bytes. N_x86 on C's source = jx86(B2), and it
  compiles C's source to B2.bin exactly.
* `objdump_check.py` already covered all 16 `jcc` conditions.

## main_checks
`X86=1 Testing/scripts/main_checks.sh` at 4066c6f (this box: 4 cores, 15 GB): "MAIN CHECKS: no FAIL".

| step | result | note |
|---|---|---|
| generated | PASS | 222 inputs/outputs as recorded |
| spec | PASS | Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS | 8 finals: propext, Classical.choice, Quot.sound |
| leanchecker | PASS | Joint, JointLean exit 0 |
| nocap | PASS | |
| bridge | PASS | BridgeReal |
| close_e2e | PASS | 16/16 |
| prelude | PASS | |
| prelude_reexport | SKIP | no `leanexport` on this box |
| arm | SKIP | ARM=1 not set |
| x86 | PASS | `nano_theorem_x86`: propext, Classical.choice, Quot.sound; `leanchecker --fresh JointCloseX86` exit 0; objdump_check 5600 instructions, 0 mismatches; test_jx86 all PASS; image_check jx86_x86.bin 28397 instructions, 0 mismatches |
| rv, root, mathlib | SKIP | ROOT=1 not run: `../deps/sail-riscv-lean-435` is not on this box. No Lean source of the root build changed (one line of Nano/Run/README.md) |
| selfhost | PASS | |
| fuzz_lean | PASS | widen_probe 79 probes on rv arm x86, 0 FAIL |
| fuzz_qemu | PASS | OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | |
| leanc | PASS | |
| nk_lean | SKIP | not in this tree |

Build note: `lake build` of the whole `NanoSrc` glob with 4 jobs ran out of memory on this box
(Nano.SelfHost.Cert.Defs55); `build X86K` (what main_checks runs) does not need that module.
