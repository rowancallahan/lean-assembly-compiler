# DUP_NANO: one copy per duplicated lemma inside Nano/

Branch `keep_round1_dupnano`, from `keep_round1_final-green` @ 4d632733. Scope: `Nano/` (the "Left, and why" rows of
`FIXDEAD.md` about duplicates). No Spec/ file, vendor model, generated file, compiler-source file or headline statement
was edited; no `sorry`/`admit`/`native_decide`/axiom was added.

## Numbers

| | before | after |
|---|--:|--:|
| `Testing/scripts/dups.py` groups (scope `Nano/`) | 82 | 35 |
| surplus copies in those groups | 98 | 40 |
| of them: one copy already imported by the rest / no shared home | 34 / 48 | 13 / 22 |
| tracked `.lean` files under `Nano/` | 576 | 578 |
| tracked `.lean` lines under `Nano/` | 123,297 | 123,115 (−182) |
| `git diff --shortstat` for `Nano/` | | 116 files, +1,360 / −1,539 |
| `cd Main && lake build Joint JointLean`, cold (con-leche already built), 4 cores / 15 GB, same host, one run each | 432.8 s wall, 1425.9 s user (958 jobs) | 415.9 s wall, 1403.1 s user (960 jobs) |

Build time did not grow (−3.9 % wall, −1.6 % user: one run each, read it as "no change").
85 declarations were deleted (77 + 6 + 2 in the three runs of the rename script) and 1,639 references rewritten.

## The tool: `Testing/scripts/dups.py`

Text only (no elaboration). Two declarations are one group when their statements are equal after: comments and
whitespace removed, binders split to one name each and renamed in order, binder kind ignored (a group whose copies
differ in kind is marked `kind≠`), a leading `∀ x,` counted as a binder, namespace prefixes dropped, active `variable`
lines counted. Theorems: statement only; defs: statement and body. It prints per copy `file:line`, full name, `private`,
a use count, and per group `home=FILE` (one copy's file is imported by all the others) or `no-home`. Tags: `SPEC`,
`SRC` (a copy in a generator-input file), `OUT` (a copy outside `--scope`). A group is a candidate: names that read the
same in two namespaces can mean different things (the `Q*` of `OwnWF` / `ParSerLen`).
`python3 Testing/scripts/dups.py [--scope Nano/] [--min 6] [--summary]`.

The first version over-counted three groups (a `let … :=` inside a statement was read as the end of the statement;
`∀ p ∈ l` as a binder); the numbers above are from the committed version, run on both trees.

## New shared files

| file | content | imports |
|---|---|---|
| `Nano/Base/U64.lean` (namespace `U64`) | `toU_toNat`, `toNat_toU`, `toU_inj`, `toU_lt`, `toNat_add`, `toU_add`, `toU_succ`, `mul_ne`, `land255`, `getLsbD_255`, `ofInt_bv` | none (Lean core) |
| `Nano/Base/BufLemmas.lean` (namespace `BufL`) | the former `Nano/Codegen/BufL.lean` (`git mv`) plus `bget_eq_getD`, `bget_bset_zero`, `getD_set`, `getD_app_left`, `getD_app_right` | `Nano.Main.Prelude` (Lean core) |
| `Nano/Parser/NdSerLen.lean` (namespace `ParSpec`) | `ser_pos`, `len_le_serL`, `mem_serL_len` (lengths of `Nd.ser` / `serL`) | `Nano.Parser.ParSpec` |

`NdSerLen` is not under `Nano/Base/`: its statements are about the parser's `Nd`, and the only file below all copies
was `ParSpec.lean` itself (a reference-grammar file, left alone).
New statements follow the owner's style: explicit `( )` binders, `∧` with parentheses, no `v`.

## What was unified (47 groups)

Method: the canonical copy is written (or kept) in one file; `Testing/scripts/archive/dup_unify.py` deletes the other
copies and rewrites every reference that resolves to them (resolution by import closure and the file's
`namespace` / `open` lines), adds the import where missing, and adapts arguments when binder kinds differ
(`tU h` → `U64.toU_toNat _ h`). It refuses a group whose copies do not have the same `dups.py` statement key unless the
copy is marked as checked by hand (8 copies: parentheses around `∧`, unused `variable` lines, binder-less `{C pos l}`).
Inputs: `Testing/scripts/archive/dup_nano_spec{,2,3}.py`.

* **`Nano/Base/U64.lean`** (11): `toU_toNat` ← `GenRef.u_toNat`, `ParInv.tn24`, `ArmRA.toU_toNat`, `ArmRA.tU`,
  `CallProbe.toU_toNat`, private `JT.tN`, private `JT.tU`; `toNat_toU` ← `GenRef.toNat_toUInt64`, `JT.c_toU_self`,
  `Templates.toNat_toU`; `toU_inj` ← private `JT.tU_inj`, `bTUInj`, `c_toU_inj`; `toU_lt` ← `LaySpec.nlt`, `JT.tU_lt`;
  `toNat_add` ← `LaySpec.uadd`, `ParInv.tn_add`; `toU_add` ← `ParInv.tu_add`, `JT.tU_add`; `toU_succ` ← `ArmRA.succU`,
  `JT.tU_succ`; `mul_ne` ← private `JT.mul_ne`, `JT.c_mul_ne`; `land255` ← `LexSpec.andm`, `CallProbe.andm`,
  `Bridge.land255`; `getLsbD_255` ← `CallProbe.g255`, `SimW.g255'`; `ofInt_bv` ← `Nano.V2B.ofInt_bv`, `SimW.ofInt_bv'`.
* **`Nano/Base/BufLemmas.lean`** (8): `bget_bset_other` ← `ParInv.bget_bset'` (the 402-use copy); `bget_bset` ←
  `OwnP.bget_bset`; `length_bset` ← `LaySpec.len_bset`, `OwnP.len_bset`, `OwnP.bset_len`; `getD_set` ← `GenRef.getD_set`,
  `OwnP.getD_set`; `bget_eq_getD` ← `GenRef.bget_eq_getD`, `DsSpec.bget_eq`; `getD_app_left` ← `OwnP.getD_app_left`,
  `NumP.getD_app_lt`; `getD_app_right` ← `OwnP.getD_app_right`, `NumP.getD_app_right`; `bget_bset_zero` ←
  `ParInv.stat0'`, `ParInv.status_bset0`.
* **`Nano/Parser/NdSerLen.lean`** (3): `ser_pos` ← `NumP.ser_pos`, `OwnP.ser_len_pos`, `Templates.ser_pos`;
  `len_le_serL` ← `NumP.len_le_serL`, `OwnP.serL_len_ge`; `mem_serL_len` ← `NumP.mem_serL_len`, `Templates.serL_mem_le`.
* **Kept where it was, the copies above it deleted** (17): `OwnP.u_add` / `u_sub` / `u_beq` / `u_lt'` ← `NumP.uadd` /
  `usub` / `ueq` / `ult`; `OwnP.bget_u` ← `NumP.bget_slot`; `LexSpec.lt_len` ← `LaySpec.toNat_lt_len`;
  `LexSpec.blockEnd_le` ← `NanoMain.blockEnd_len`; `ArmRA.armReg_lt` ← private `JT.aR_lt`; `ArmRA.shr_eq` ← `JT.xsh`;
  `ArmRA.u_split` ← `CjU.recJ`; `ArmRA.flat_len` ← `NanoMain.flat_len`; `NanoMain.setK_length` ←
  `Templates.setK_length`; `RN.toNdL_cons` ← `ParRun.toNdL_cons`; `ParInv.mkNode_leaf` ← `mkNode_leaf0`;
  `ParInv.ShOpt.det'` ← `ShOpt.same`; `Proven.aligned_v` / `aligned_p` ← `Proven.G.aligned_v4'` / `aligned_p4'`.
* **Moved next to the definition they are about** (7): `CallProbe.ea_zero` (`Run/Call.lean`) ← `JT.ea0`, private
  `JT.ea_zero`; `CallProbe.sbm_other` (`Run/Call.lean`) ← the copies in `StartCode.lean` and `SimX.lean`;
  `NanoMain.kinds_cases` (`SelfHost/Bridge/MainTy.lean`, after `primK`) ← `kinds_cases`, `kinds_cases'`;
  `ParInv.ShapeCode.ne0` (`Parser/ParRep.lean`) ← `ShapeCode.ne0`, `shapeCode_ne0`; `ParRun.pTy_nat_arrow`
  (`Parser/ParRunTy.lean`) ← `pTy_nat_arrow`, `pTy_nat`; and two defs: `ParInv.v9w` (`ParRep.lean`) ← `v9w`, `cwC`;
  `ParRun.Frame.isFlat` (`ParRun.lean`, next to `Frame.isTy`) ← `Frame.isFlat`, `Frame.isFl` (the bridging lemma
  `ParInv.isFlat_eq` is gone with it).
* **`CallProbe.At.at`** (1, three copies): ← `CallProbe.At.get` (no user) and `Templates.At.get` (`StartRun.lean`).

Two deleted copies were `@[simp]`: `OwnP.bset_len` and `Proven.G.aligned_{v,p}4'`. Their files now say
`attribute [simp] BufL.length_bset` (`OwnPProg.lean`) and `attribute [simp] aligned_v aligned_p` (`GenMem.lean`) at the
same place, so the simp set of every importer is as before.

## Edits outside Nano/ (forced by the renames)

| file | change |
|---|---|
| `bridge/lakefile.toml` | module list of `NanoExpr`: `Nano.Codegen.BufL` → `Nano.Base.BufLemmas`, `Nano.Base.U64`, `Nano.Parser.NdSerLen` (one line) |
| `Arm/apc/lakefile.toml` | module list: `Nano.Codegen.BufL` → `Nano.Base.BufLemmas`, `Nano.Base.U64` (one line). NOT built here |
| `Testing/x86/X86K/XTop.lean`, `XTrans.lean` | 13 lines: 15 references to removed names (`tU_lt`, `tU_succ`, `ArmRA.toU_toNat`) now `U64.toU_lt _ _`, `U64.toU_succ _`, `U64.toU_toNat _` |

No `.lean` file under `bridge/`, `Arm/` or `Main/` uses a removed name (the script scans those trees too).
No script, generator, `Spec/` file or headline statement names a removed lemma (`git grep -w` of the 68 old names).

## Left, and why (35 groups)

| groups | why |
|---|---|
| 10 with a copy in compiler source (`C.g17` = `C.w0` = `C.e0` = `C.t18` = `C.o0` = `C.u20`; `C.e31` = `C.o11`; `GenArm` `C.a3` / `a4` / `a35` = `JArm` `C.e51` / `e52` / `e50`; `C.e30` = `C.e66`; `JArm` `C.e60` / `e61` / `e14` = `JT.eqb` / `neb` / `sneg`; `Nano/Lib/Math.lean` `umax` = `OwnP.mx`) | task rule 4: `Gen`, `Dsg`, `Own`, `NumC`, `Emit`, `Dec`, `JArm`, `GenArm`, `Lib/Math` are nano source text |
| 9: `qE_step` … `q_all` (`OwnWF` / `ParSerLen`) | same text, different `QE` … `QU` per namespace: the statements differ (FIXDEAD: needs one generic induction scheme) |
| 9 def pairs across stages: `GenRef.tg` = `LaySpec.wd`; `LaySpec.bv` = `NumP.w2` = `ParInv.b01`; `OwnP.b2n` = `ParRun.bm`; `GenRef.Item` = `NumP.T3`; `ExprSpec.psSh` = `ParRun.psCode`; `Templates.fsXk` = `NanoMain.fsS`; `Proven.Mach.le8` = `Proven.le8`; `ArmRA.le4` = `SimW.le4`; `ExprSpec.exPair` = `ParSpec.ex2` | definitions, not lemmas: each is unfolded by name in its proof family and appears in that family's statements; the short names (`bv`, `tg`, `bm`, `w2`) are also local identifiers, so a token rename is not safe; `ArmRA.le4` is used by `Arm/apc`. A shared name is the owner's choice (candidates: `U64.ofBool`, `BufL.getN`) |
| `NanoMain.g40_le4` = `SimW.g40_bytes` | same statement only after `le4` is one definition (row above) |
| `NanoMain.mC` = `Cert.Sh.mLean`; `NanoMain.BndP` = `OwnWF.Bnd`; `ExprSpec.SelfInE` = `NanoMain.SelfIn` | statement-level definitions (`Nano/Main/Sem.lean`, `SelfLink.lean`), as in FIXDEAD |
| `noNil_CE` = `noNil_C`, `len_CE` = `len_C` (`Expr/SelfSrc.lean` / `Main/SelfC.lean`) | `decide +kernel` facts in the two memory-heavy modules (12 GB each); neither imports the other, and a shared file would put the heavy check under both |
| `NanoMain.foldl_add` = `ParRun.foldl_add_gen` | a `List Nat` fact with one use each; there is no shared list-facts file and one lemma does not justify one |

`Templates.gen_main` / `gen_mainN` (listed in FIXDEAD) are not duplicates: `gen_mainN` has more conjuncts; the earlier
match came from the `let` truncation described above.

## Verification

Container: 4 cores / 15 GB, Lean 4.35.0-rc3, `../deps/sail-riscv-lean-435` @ dc3e7a5e, con-leche 3b37939f,
`../deps/kraken` @ 120924f9. Lean sources as of d0c48cb (the commit before this note; the note's commit changes no `.lean`).

| step | result |
|---|---|
| `cd Main && lake build Joint JointLean` (cold, timed above) | exit 0, 960 jobs |
| root: `lake build` (default targets), then `lake build Nano` = every `Nano.*` module, RISC-V-model files included | exit 0, 762 jobs (`Nano.Expr.SelfSrc` and `Nano.Expr.CLean` each built alone first: together they exceed 15 GB; neither is changed here) |
| `python3 Testing/scripts/generated.py --check` | 222 inputs/outputs as recorded |
| `ROOT=1 X86=1 Testing/scripts/main_checks.sh` | MAIN CHECKS: no FAIL, exit 0 |
| `sorry` | no build log of the above contains `sorry`; the diff adds no `sorry` / `admit` / `native_decide` / `axiom` |

`main_checks.sh` lines: PASS generated, spec (16 files), joint (8 finals on `[propext, Classical.choice, Quot.sound]`),
leanchecker (`--fresh Joint`, `JointLean`), nocap, bridge (standalone `lake build BridgeReal`: the edited module list),
close_e2e (16/16), prelude, x86 (X86K and `JointCloseX86` build, `nano_theorem_x86` on the 3 standard axioms,
leanchecker, objdump / native / `test_jx86` checks: this covers the two edited X86K files), rv (`nano_theorem_rv`:
axioms = the pinned `C_correctLO` list, leanchecker `--fresh JointCloseRV`), root (8 REVIEW theorems, axioms as pinned),
selfhost (SELFHOST GATE PASSED: fixpoints, cross matrix, subset, ast), fuzz_lean, fuzz_qemu, fuzz_j, mathlib, leanc.
SKIP prelude_reexport (no `leanexport` on PATH), arm, nk_lean.

NOT verified:
* `ARM=1` (no DeepMind ARM model here). What this branch changes for it: one line of `Arm/apc/lakefile.toml` (the
  module list names `Nano.Base.BufLemmas` and `Nano.Base.U64` instead of `Nano.Codegen.BufL`; `Nano.Parser.NdSerLen`
  is covered by its `Nano.Parser.+`) and Nano files that `Arm/apc` imports (`ArmRA*`, `JArm*`, `NatA/*`: all built here
  at the root). No `Arm/apc` `.lean` file uses a removed name. S5 should run `ARM=1`.
* `Testing/scripts/sorry_scan.sh` (the `sorryAx` scan of every constant): started, stopped after 20 minutes without a
  result; replaced by the log check in the table.
