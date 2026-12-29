# DEF_CAP: the parser's def cap, 512 -> 2048

Branch `keep_round1_defcap`, base `keep_round1_wave1` @ c96eac2c. Compiled parser and its proof only: nothing under `Spec/`,
no headline statement and no axiom list changed.

## Result

* A program may have 2,048 defs (was 512), counting `m`. One more is rejected with empty output.
* All defs together may have 8,192 parameters (was 4,096). This list had to grow too: C has 3.6 parameters per def, so
  4,096 entries would have become the real limit at about 1,100 defs.
* `self_X` (499 defs) with 60 extra defs compiles and passes its native x86-64 fixpoint.
* C still has 381 defs with the same numbers, so `SelfInQuiet` / `SelfInPath` needed no re-indexing.

## Design

* `Par1.lean`'s generated layout block is the one source of the numbers. Three of its constants were read by nobody and now
  carry the cap: `d2` = def cap (and the callee id of prim `p` is `d2 + p`), `d6` = start of the parameter codes, `d8` = how
  many there are. The shape table starts at `d6 + d8`.
* `Nano/Parser/ParLayout.lean` (new) gives the proofs names for these numbers. `ly%cap`, `ly%npar`, `ly%par`, `ly%shp`,
  `ly%bnd`, `ly%hsh`, `ly%tok` are read from the layout block and elaborate to plain numerals, so `omega`, `simp` and `decide`
  work as before. `ParInv*.lean` uses the names wherever a number depends on the cap. Regions below the def table (tasks, operands,
  nodes) do not move and keep their numerals.

## How to raise it again

1. Change `DEFCAP` in `Testing/nano/v2self/gen_layout.py` and run it from the repo root.
2. Rebuild. Tried with 4,096: `Nano.Parser.ParInvRun` (all of the parser simulation) builds with no proof edit.
3. Regenerate the self-host files: `Testing/scripts/generated.py --list` prints the commands; `boot/fixpoint.sh` gives `B2.bin` (copy to
   `B3.bin`, update `B2.sha256`), `native_arm/test_native.sh` gives `GA_arm.bin` (update `SHA256SUMS`). Then `generated.py --write`.

4,096 is the ceiling for this recipe: the ownership checker (`w29` in `Drop.lean`) takes at most 4,096 defs.

## Cost

| | before | after |
|---|---|---|
| work buffer before the tokens | 185,408 words | 201,792 words |
| work memory touched, 1-line program | 1,608 KB | 1,728 KB |
| work memory touched, self_S | 11,628 KB | 11,688 KB |
| highest heap address used, 1-line program | 436,212,032 | the same |
| instructions, 1-line program | 5.68 M | 6.14 M |
| instructions, self_S (each compiler on its own source) | 1,896.8 M | 1,898.0 M |
| B2.bin | 609,692 bytes | 608,292 bytes |

Memory was measured with a patched copy of `run/nanorun.c` (4 KB pages written in the work area), B2 on RISC-V. The growth is the
larger table, which is zeroed at start; 4,096 defs would add another 24,576 words.

## Tests

* `Testing/nano/v2self/parcap/def_cap.py` (new): 511, 512, 513, cap-1, cap, cap+1 defs in three program shapes (independent defs, a
  call chain, fuel loops), and the parameter limit at 4096, 4097, cap-1, cap, cap+1. Accepted programs are also run and their output checked.
  23/23. With the old B2 it fails 12, as it should.
* `Testing/nano/v2self/parcap/self_x_pad.sh` (new): self_X + 60 defs = 559 defs, fixpoint holds.
* Same code as before: old and new B2 on 565 `.lean` files (examples, edge programs, probe set, programs, library). The old one accepts
  370; the new one gives identical bytes on all 565.
* `parcap/cap_test.lean` and `cap_regress.py` test the width cap, not this one; unchanged.


## Checks

`ROOT=1 X86=1 Testing/scripts/main_checks.sh`, 4 cores, 15 GB. The full run was on `9966ae5` and failed `bridge`, `close_e2e`,
`root`, `mathlib`: `ParLayout` was missing from the globs in `bridge/lakefile.toml`, and `Nano/Tests/SelfInPath.lean` had the old token
base as a number (it now uses `ly%tok`). Both are fixed in `e8c5587`, where the four were run again, with `generated`, `spec` and `joint`.
The other steps were not repeated: the fix touches only that glob list and two files under `Nano/Tests/`.

| step | result |
|---|---|
| generated, spec, joint (8 finals on the 3 standard axioms) | PASS |
| leanchecker --fresh Joint, JointLean | PASS |
| nocap, prelude, leanc | PASS |
| bridge, close_e2e, root, mathlib | PASS (second run) |
| x86, rv (77 pinned axioms, leanchecker) | PASS |
| selfhost, fuzz_lean, fuzz_qemu, fuzz_j | PASS |
| `native_x86/test_jx86.sh`, `native_arm/test_native.sh` (run alone) | PASS |
| arm | not run: no DeepMind model on this box |
| prelude_reexport, kernels, probes, nk_lean | skipped (tool missing or optional) |

Cold build of `Main` (`lake build Joint JointLean`, con-leche already built, idle box, one run each): `c96eac2c` 480 s, this branch
506 s (+5 %).

## Left to do

Run the main checks with `ARM=1` (`Main/lakefile-arm.toml`). Files changed in the ARM closure: in `Nano/Parser/`, `Par1`, `ParLayout` (new),
`ParRep`, `ParRun`, `ParInv*`; in `Nano/SelfHost/`, `Cert/PC`, `Cert/Specs`, `SrcLink/{Chain,Data*,Top}`; `Nano/Expr/LeanC`. No file
under `Arm/` changed.
