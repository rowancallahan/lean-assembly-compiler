# VAR_SHIFT: shift amounts that are not numerals (`a <<< b`, `a >>> b`)

Branch `keep_round1_varshift`, base `keep_round1_final-green` @ 52b8f82f. FEATURE_BLOCKERS.md row 20.

## What changed, in plain words

Before: the right operand of `<<<` / `>>>` had to be a numeral (`a <<< 3`). Now it is an operand like that of any other
binary operator: a variable, a call, a parenthesised expression (`a <<< b`, `a >>> (b + 1)`, `a <<< f b`). The meaning
is Lean's: `UInt64.shiftLeft a b` shifts by `b mod 64` (core: `{ toBitVec := a.toBitVec <<< (b.mod 64).toBitVec }`), so
`a <<< 64 = a`, `a <<< 65 = a <<< 1`, `a <<< (2^64 - 1) = a <<< 63`.

## Where the restriction was

Only in the parser. Nothing under `Spec/` changed, and nothing in `Sem`, the code generator or the three back ends.

* `Nano/Parser/ParSpec.lean` (`pLoop`, the reference grammar; a conjunct of `pOf`, so part of the statement): the
  special case "after `<<<` / `>>>` read one numeral" is gone; a shift now takes the same path as `+`: parse the right
  operand at precedence 76, require one word on both sides, build `.bin op a b`. A numeral amount gives the same node
  as before (`.bin op a (.const k)`), so every program that compiled before compiles to the same code.
* `Nano/Parser/Par1.lean` (the self-hosted parser): `v101` no longer branches on op 6 / 7; `v102` (task 49) is removed.
* `Nano/Parser/ParRun.lean` (the frame machine between the two): frame `shiftNum` is removed.
* `Nano/Parser/NumSpec.lean` (`col`, the numeral typing check; also a conjunct of `pOf`): one more condition on a shift,
  `!spineLet f b`: the amount may not have a `let` on its result spine. See "The amount rule" below. Its
  implementation `Nano/Parser/NumC.lean` (`u42`) makes the same test (`u17` on the amount) and `NumPCol.m_col_shift`
  proves it.
* Proofs that follow: ParInduct (the `shift` clause of `LoopCl` is gone; `bin` lost the hypothesis "not a shift"),
  ParRunExpr (`binLoop_inv`, the operator loop), ParInvBuild (`v101_eq`, `h_binLoop`), ParInvNum (`h_shiftNum` removed),
  ParInvRun / ParInvState / ParRunWF / ParRunWFFr / ParRunSmall (one frame fewer), SelfOKP, MainTyP, ParSerLen,
  NumPCol, NumPMain, bridge `Bridge/Gen/NoContZ.lean` (one clause fewer). No new lemma was needed.

Why nothing else: the back end never had a "shift by constant" form. A numeral amount was already loaded into a register
and the shift done by the register instruction (`OpTab` rows 6 / 7: J `alu 6/7`). So:

| target | instruction | how it masks the amount | where that is proved |
|---|---|---|---|
| J (abstract machine) | `alu 6` / `alu 7` | `OpTab.row`: `alu := (· <<< ·)` / `(· >>> ·)` on `UInt64` = Lean's own operators (mod 64) | `Sem` uses the same table column `lean` |
| RISC-V (Sail) | `sll` / `srl` | low 6 bits of rs2 (`Spec/Code.lean`: `a <<< (b.toNat % 64)`) | `Nano/Base/Riscv/Steps/GenALU.lean` `step_sll`, `step_srl` |
| AArch64 (DeepMind) | `lslv` / `lsrv` (`0x9AC02000` / `0x9AC02400`) | amount mod 64 | `Nano/Run/A64Sem.lean`, `ArmNat.lean` (register ALU) |
| x86-64 (Kraken) | `shl` / `shr r, cl` | `cl` masked to 6 bits for 64-bit operands | `Testing/x86/X86K` (`XSem`, `XStep`) |

These proofs were already stated for an arbitrary register amount; none of them changed.

## The amount rule (`!spineLet f b`)

A shift is not `binop%` in Lean: the amount has no expected type when Lean elaborates it. A tuple `let` (a `match`
after desugaring) whose value is numerals only is then typed `Nat`, and `UInt64 <<< Nat` has no instance:
`c <<< (let (p, q) := (1, 2); p)` is rejected by Lean. Without the rule nano accepted it (found by
`Testing/nano/varshift/amount_probe.py`: 72 of 4038 programs, all with this one amount form). NumSpec already has this
rule for the operands of the other operators, for comparisons and for a shift's left operand (`spineLet`, LEAN_DIFF M15 /
M16); the amount now gets it too. It is conservative: `c <<< (let k := 3; k)` and `c <<< (match i with | 0 => 1 | _ => 2)`
are valid Lean and are rejected by nano. Write `let k := 3; c <<< k`.

Still rejected, as before: a literal-only left operand (`1 <<< b`: Lean would type it `Nat`), a numeral left of a shift
in one operator tree, also inside an amount (`a <<< (1 + (b <<< 2))`, Lean rejects it too).

## Nano/Lib/Math.lean (popcount / clz)

Not rewritten. `upopl` and `uclzl` shift the value by 1 each round and read bit 63. With a variable amount the loop
would read bit `i` instead (`(v >>> i) &&& 1`), which needs one more loop variable and is not shorter or faster; the
proofs against `BitVec.cpop` / `BitVec.clz` stay as they are. Only the stale comment ("shifts only by numerals") is
removed.

## Tests

* `Testing/nano/varshift/varshift_diff.py` (new; gate step `varshift`): driver `shift.lean`, 20 operations
  (`a <<< b`, `a >>> b`, amounts that are sums, masks, an `if`, a call, a `let`-bound numeral, a shift; numeral amounts 0,
  63, 64, 65, 2^64 - 1; `a <<< b >>> c`, `a >>> b * c`). 1681 cases (edge amounts 0, 1, 63, 64, 65, 127, 128, 2^63,
  2^64 - 1, … and seeded random). RISC-V (qemu) = native ARM (qemu) = x86-64 (native, J → x86-64 translator) = `Sem` =
  Lean `#eval` of the same text = a Python model.
* `Testing/nano/varshift/amount_probe.py` (new; gate step `varshift` runs every 9th program): 4038 programs = left
  operand × amount form × context. Rule checked: nano accepts ⇒ Lean accepts and the outputs agree on 5 inputs.
* Fuzz generators now produce variable and out-of-range amounts: `fuzz_syntax.py` (nano vs Lean), `prec_fuzz.py`
  (precedence chains vs Lean), `nanogen.py` (qfuzz: nano vs `Sem` on QEMU), `pargen.py`.
* `ParSpec.lean` `#guard`s (the old "shift by a variable is rejected" guard is replaced), `syntax_regress.py` (+4 cases).

## Found on the way (older than this change, not fixed here)

Two programs that nano accepts and Lean rejects, both with a numeral shift amount or no shift at all, both also
accepted by the base compiler (`B2.bin` @ 52b8f82f):

1. `let (p, q) := (1, c <<< 3); p + q` : Lean types `p` as `Nat` (`HAdd Nat UInt64`). A numeral tuple field next to a
   field holding a shift.
2. `let t := (let (p, q) := (1, 2); p); c + t` : Lean types `t` as `Nat`. A slot bound to a tuple `let` of numerals,
   later used as `UInt64` (the same with `c <<< t`).

Both are gaps of `NumSpec` (the strict-subset rule), in code this task did not touch. They need an owner decision
because `NumSpec` is part of the statement.

## Trust

`ParSpec.pLoop` and `NumSpec.col` are read with the statement (conjuncts of `pOf`); both changed as described. No file
under `Spec/` changed. No new axiom, no `sorry`. Headline theorem texts unchanged.

## Hand-indexed test proofs

Removing the parser def `v102` (the old numeral-amount task) moved every later def of C's source down by one.
`Nano/Tests/SelfInQuiet.lean` (list `S` of push-free defs, now 247) and `Nano/Tests/SelfInPath.lean` name defs by
number, so their numbers were shifted by hand. Any other branch that adds or removes a def before those will hit the
same thing.

## Gate (main_checks.sh, ROOT=1 X86=1, 15 GB box, 89 min in total)

PASS generated, spec, joint (232 s), leanchecker (915 s), nocap, bridge, close_e2e, prelude, x86 (745 s), rv (789 s),
selfhost, fuzz_lean, fuzz_qemu, varshift, fuzz_j, mathlib, leanc. root failed on the first run (the two files above),
then passed after the re-index when re-run by hand: full root build, the five root targets, review_axioms (8 theorems,
axioms as pinned). SKIP prelude_reexport (no leanexport), nk_lean (not in this tree), arm (not run here: needs ARM=1;
touched files in the ARM closure are Par1/NumC through the regenerated B2_arm.bin, GA_arm.bin, Cert, SrcLink; no file
under Arm/ or Nano/Run changed; test_arm.sh and test_native.sh pass).
No clean cold timing of the base was taken, so no before/after build number; the change removes proof text.
