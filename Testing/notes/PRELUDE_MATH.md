# PRELUDE_MATH: basic math for nano programs (branch keep_round1_preludemath, 2026-12-05)

Goal (owner): a few basic math functions usable from nano programs, behaving exactly like Lean's definitions.
Result: all eleven functions go by **route (a)**, a library of nano source (`Nano/Lib/Math.lean`) that programs
prepend, with Lean proofs that each def equals Lean's own definition (`Nano/Lib/MathProof.lean`). **Route (b)**
(new prelude constants) was analysed and stopped: every version of it that makes a function callable changes
statement-level definitions or `PreOk`'s tables (§3). No owner action is needed for what was delivered; §3 lists
what route (b) would need if the owner wants it.

## 1. How "the prelude" works today (Phase 1)

There are two preludes, and only the first is visible to programs.

1. **The nano prelude** `Nano/Main/Prelude.lean`: `rd len put len' Buf bnew bsize bget bset bpush`, real Lean defs.
   The front end knows them by name as fixed primitives (`Sem.prim` 1–9 in `Nano/Main/SemCore.lean`), next to the
   fixed operators (`binop` 1–10: `+ - * &&& ||| <<< >>> ^^^ / %`; conditions `==`, `<`). Any other name a program
   uses must be one of its own defs. There is no import or include mechanism: a program is one list of defs.
2. **The model prelude** `Testing/denotes_real/tinyg.ndjson`: lean4export of `TinyG.lean`, 2,892 constants (the
   Lean core closure of the nano prelude, plus the equations the bridge evaluates with: `br_add64`, `ite_lt_gen`,
   …). `check_prelude.sh` pins its sha256 (`f5f477aa…`) and the count 2892, and runs `CheckPrelude.lean`: con-leche
   `.verified` accepts `closePre tinyg` (`PreludeOk.acc`) and `PreOk pre = true` (`PreludeOk.ok`). That is the
   one external run behind the headline (Testing/TRUST.md "THE ONE CHECK").
   * `Close.PreludeOk` (bridge/Bridge/Close/Final.lean:349) = `acc` ∧ `ok`; a hypothesis of `Joint.nano_theorem`.
   * `PreOk` (bridge/Bridge/Close/Gen.lean:152) is a generic Bool "contains" check: the list has the engine's heads
     (`preOkM`: `NanoDen.defHeads`, `NanoLDen.defHeadsL`, `Gen.fragPreDefs` = `GenTabs.headsX` minus specials), the
     stored equations (`NanoRDen.opEqT`, `Gen.bufEqT`, `GenTabs.thmsAll`), the `Nat` pin, the inductive blocks,
     `Prod.casesOn`/`pcases_mk`, the deq / base-`ite` / `*_gen` / `ideq` / `nrec` theorems, `bool_sep`, and no
     installed name is a `closeName` (`nanoProg.…`, `m`, `k.…`, `kb.…`, `ite_*.p_…`). Extra constants are allowed.
   * `GenTabs` (bridge/Bridge/GenTabs.lean) are those tables: which prelude heads and equations the translation `tr`
     and the typing engine may use. `preNameRoots` (Close/PreNames.lean) is a generated table used only by the
     `preName` predicate (CloseE2E's freshness print); it is not part of `PreOk`.
   * `envClose envPre kf o = extL envPre (groupsOf kf o)`: the PROGRAM's defs (renamed `nanoProg.*`) are added to
     the prelude env as records, checker-free. `close_prog` covers every `o` that `emitXs` produces, whatever its
     defs are. So a library written as program defs is covered by the existing theorems with no change.

## 2. Route per function (all route (a))

| function | nano def(s) | equals (Lean, `Nano/Lib/MathProof.lean`) | notes |
|---|---|---|---|
| min | `umin` | `min a b` (`umin_eq`) | `minOfLe` on UInt64 |
| max | `umax` | `max a b` (`umax_eq`) | |
| abs difference | `uabsdiff` | `max a b - min a b` (`uabsdiff_eq`) | no Lean def of its own |
| pow | `upowl`, `upow` | `a ^ e.toNat` = `UInt64.pow` (`upow_eq`) | square-and-multiply, 64 fuel; Lean's own recurses e times |
| gcd | `ugcdl`, `ugcd` | `Nat.gcd a.toNat b.toNat` (`ugcd_toNat`) | Euclid, fuel 130 = 2·64 + 2 (the remainder halves every two steps, `gN_gcd`) |
| isqrt | `usqrtl`, `usqrt` | `Nat.sqrt v.toNat` (`usqrt_toNat`) | bit by bit from 2^31, 32 fuel; `(r+b)²` never overflows |
| log2 | `ulog2l`, `ulog2` | `UInt64.log2 v` (`ulog2_eq`) | `UInt64.log2 0 = 0` |
| mul mod | `uaddmod`, `umulmodl`, `umulmod` | `UInt64.ofNat (a.toNat * b.toNat % m.toNat)` (`umulmod_eq`) | double-and-add, no overflow; m = 0 gives `a * b` (Nat's `x % 0 = x`) |
| pow mod | `upowmodl`, `upowmod` | `UInt64.ofNat (a.toNat ^ e.toNat % m.toNat)` (`upowmod_eq`) | m = 0 gives `upow` |
| popcount | `upopl`, `upopcount` | `UInt64.ofBitVec v.toBitVec.cpop` (`upopcount_eq`) | same bit order as `BitVec.cpopNatRec` (bit 63 first) |
| clz | `uclzl`, `uclz` | `UInt64.ofBitVec v.toBitVec.clz` (`uclz_eq`) | mirrors `BitVec.clzAuxRec`; `uclz 0 = 64` |

All eleven theorems: axioms within `[propext, Classical.choice, Quot.sound]`; no sorry. Why (a) for each: every one
is expressible in the subset (UInt64 words, numeral shifts, fuel loops), so it needs no compiler, statement or
prelude change, and the existing headline theorems already cover programs that use it.

Subset constraints met on the way: when this was written B2 rejected shifts by a variable (`v >>> i`; allowed since
VAR_SHIFT.md), so popcount/clz shift by 1 and read bit 63 (kept: with a variable amount the loops would need an extra
index and be no shorter); loops recurse on a Nat fuel with a numeral bound; names avoid Lean's root names (`min`, `max`) so that the
library also elaborates as Lean.

**What the proofs say and what they do not.** `MathProof.lean` proves, in Lean's kernel, that the library's defs
(as Lean defs) equal Lean's definitions. The headline proves that a compiled program behaves as its source's Lean
meaning (`Ev`/`Sem` on the machine, and `Denotes` in con-leche's model). The two are not composed into one
theorem here (the headline's model side is in con-leche's `Denotes`, not Lean's `Eq`); together they say: the
compiled code computes the nano defs, and the nano defs are Lean's functions.

## 3. Route (b), new prelude constants: stopped (needs the owner)

A constant added to `TinyG.lean` (say `gcd`) is not reachable from a nano program. To make it callable, all of:
1. the front end must resolve the name: Nano/Lexer, Nano/Parser (prims are a fixed list; STRICT's area);
2. `Sem.prim` (Nano/Main/SemCore.lean, the statement's `Sem`), `emitXs`/`Ev` (Nano/Expr, statement words) and `tr`
   (bridge, statement word) must give it a meaning;
3. Gen/GenArm and every back-end proof (RISC-V, ARM) must compile it;
4. the bridge tables `GenTabs.headsX` / `GenTabs.thmsAll` must list its head and equations; those ARE `PreOk`'s tables
   (`preOkM`), so `PreOk` would require more of the prelude, i.e. its meaning changes;
5. tinyg.ndjson must be re-exported: new sha256 and constant count in check_prelude.sh, and a new con-leche run.

Steps 2 and 4 change headline definitions or `PreOk`'s tables, which the task rules forbid without the owner. A
re-export of tinyg with extra constants and NO table change is allowed by `PreOk`'s "contains" shape (only the pinned
sha256/count in check_prelude.sh would change), but it gives programs nothing, because no nano name reaches the new
constant. So route (b) was not started. Nothing in `bridge/`, `Spec/`, `Nano/Lexer`, `Nano/Parser`, `Nano/Expr`,
`Nano/Main` or tinyg.ndjson changed on this branch.

## 4. What changed

* `Nano/Lib/Math.lean` (nano source with `--` header lines), `Nano/Lib/MathProof.lean`; lakefile: lib `NanoLib`
  (`Nano.Lib.+`), added to `defaultTargets`. Both import only Lean core.
* `Testing/nano/lib/`: `calc.lean`, `math_diff.py`, `MathE2E.lean`, `examples/{gcd,isqrt,powmod,bits}.lean`,
  README.md.
* `Testing/scripts/main_checks.sh`: step `mathlib` (build NanoLib, axioms of the eleven theorems, MathE2E,
  math_diff.py with `SEED`).
* Nano/README.md: the `Lib/` row and counts.

## 5. Results (this branch, 4 cores / 15 GB container, Lean 4.35.0-rc3, deps rv-regen435 @ dc3e7a5e, con-leche 3b37939f)

* `Testing/scripts/main_checks.sh` with ROOT=1: **no FAIL**, wall 2,720 s. PASS: generated, joint (8 finals on the 3
  standard axioms), leanchecker --fresh Joint/JointLean, nocap, bridge, close_e2e (16/16), root (review_axioms: 8
  theorems, axioms as pinned), selfhost (B3 = B2, Cert/SrcLink regenerate, GA_arm fixpoint, B2_na(C) = B2.bin, cross
  matrix, subset), fuzz_lean, fuzz_qemu, fuzz_j, **mathlib** (seed 20261203: 728 cases, 681 also against Lean's own
  defs, 4 examples, all columns equal; MathE2E 5/5), leanc. SKIP: arm (JointCloseDM, S5), nk_lean (not in tree).
* `math_diff.py` at its default seed 20261205: 728 cases (676 against Lean's own defs), 4 examples: RISC-V = ARM =
  Sem = Lean #eval = Lean's own defs = Python. Negative check: with `ugcd`'s fuel cut to 40 it reports a DIFF (the
  consecutive-Fibonacci case needs 92 Euclid steps).
* Axioms of the eleven theorems: 7 × `[propext, Classical.choice, Quot.sound]`, `ulog2_eq` `[propext, Quot.sound]`,
  min/max/absdiff `[propext]`. No sorry/admit/native_decide in Nano/Lib (text scan; `sorry_scan.sh` itself was
  OOM-killed here, exit 137, loading all 616 modules in one process; it is not a main_checks step).
* Spec/ matches FROZEN.sha256 (spec_check.sh); no file under Spec/, Main/, bridge/ changed.
* Build cost: `lake build NanoLib` = Nano.Lib.Math 0.4 s + Nano.Lib.MathProof 1.9 s. The root build (790 jobs,
  2,147 s here) does not import them; the Main/ and bridge/ builds do not see them. The gate gains the mathlib step
  (133 s, mostly QEMU runs and the `Sem` batch).
