# FE_ASCRIBE: type ascription on a let (keep_round1_feascribe, 2026-12-26)

Row #19 of FEATURE_BLOCKERS.md. Base: `keep_round1_final-green` @ 52b8f82f. Probes: NANO_NARROWER NN-2, NN-7, NN-11
(branch `keep_round1_narrow`). Earlier attempt: FRONTNARROW.md §3 (branch `keep_round1_frontnarrow`), stopped because a
typed numeral has to go through ParSpec, NumSpec and the parser proofs.

## What landed

`let x : UInt64 := E; B` is accepted. It is compiled as `let x := E ||| 0; B`.

* The rewrite is in the desugar stage, on token words, before the match desugaring. The two tokens `: UInt64` are
  dropped and the tokens `||| 0` are put before the `;` that ends this let. Lets and their `;` nest like brackets, so
  the rewrite keeps a stack with one flag per open let (flag set = ascribed).
* Nothing after the desugar stage changed: the parser, NumSpec, ownership, code generation and the three back ends see
  an ordinary let whose value ends in `||| 0`.
* Cost at run time: one `or` with the constant 0 per ascribed let. Token count: plus 8 words per ascribed let.
* A text without `let x : UInt64 :=` goes through unchanged and without allocating (a prescan decides), so the
  old programs are compiled as before (`Testing/scripts/regress_fuzz.py -n 150` with the 52b8f82f binaries as old:
  150 fuzz programs, 9 examples and the compiler's source, same verdicts and outputs on RISC-V and ARM, 0 regressions). The compiler itself grew: `B2.bin` 609,692 → 617,888 bytes, `GA_arm.bin` 614,908 →
  621,296 bytes.

## Why `||| 0` and not plain erasure

Plain erasure (drop `: UInt64`, keep the rest) is wrong at the token level, in two ways:

1. The value may not be a UInt64 at all. `let a : UInt64 := bnew; put [] 1` is rejected by Lean; with the ascription
   erased nano accepts it. The desugar stage has no types, so it cannot check this itself.
2. Lean types a numeral late. `let a := 5; if a == 3 …` is a Nat comparison in Lean, and nano accepts it only as a
   comparison of small numbers. With the ascription Lean makes `a` a UInt64 at once; whether the rest of the def then
   still elaborates depends on NumSpec's order rules, which were written for the text without the ascription.

`E ||| 0` makes the existing checks do the work:

* the parser accepts `|||` only on UInt64 operands (`ParSpec.isU`), so a Buf, list, pair or the input as `E` is
  rejected;
* NumSpec treats a numeral-only `E ||| 0` as arithmetic, and arithmetic is accepted only in a class that some other
  use makes UInt64 (`g.ar && !isU` rejects the rest). So the Nat-by-default case of point 2 is rejected, not guessed;
* in Lean `E ||| 0` has a type only when `E` is a UInt64 (or a numeral that ends up one), and then `E ||| 0 = E`
  (`UInt64.or_zero`). So if Lean accepts the rewritten text, it accepts the ascribed text with the same value.

The last point is the one thing that is argued and tested, not proved in Lean: it is a statement about Lean's
elaborator, like the match desugaring before it. It sits in the trusted spec `DsSpec.asc`.

Where `||| 0` lands when `E` is not an operator tree: `|||` is the weakest operator, so `a + b ||| 0` is `(a + b) ||| 0`.
For `E = if c then t else e` it becomes `if c then t else (e ||| 0)`, and for `E = let y := v; b` it is `b ||| 0`.
Both still force the whole value to be a UInt64: the branches of an `if` must have one type, and NumSpec puts the
numeral-only branches of one `if` in one class.

## Accepted and rejected (checked against Lean 4.35.0-rc3)

`Testing/nano/v2self/fuzz/widen_probe.py`, 50 probes with the prefix `asc`, RISC-V and native ARM under qemu,
0 FAIL (a FAIL is nano accepting what Lean rejects, or a different output).

Accepted, same output as Lean's `#eval` (21 probes): a typed value; a numeral used with a typed operand
(`let a : UInt64 := 5; put [] (a + rd x 0)`), as a `put` argument (`300`), the largest numeral; a shift; an operator
tree with `|||` in it; `if` values; a let as the value (either or both ascribed); several lets in a row; inside
parentheses, `if` branches, match arms, a fuel loop, a def with parameters; no spaces (`let a:UInt64:=rd x 0;`).

Rejected by nano and by Lean (20 probes): a Buf, list, `put …`, pair or the input as the value; the ascribed name used
as fuel, as a Buf, as a list; an `if` with a Buf or list branch; an inner let whose body is a Buf; no value; `=` for
`:=`; no type; an unknown type; two types; a missing `;`; a stray `;`; a value that closes a parenthesis; a numeral
left of a shift (`let a : UInt64 := 7 + (rd x 0 <<< 3)`: Lean rejects this one with the ascription too).

Rejected by nano, accepted by Lean (narrow, 9 probes):
* `let a : UInt64 := 5; if a == 5 …`: the numeral is only compared, nothing else makes it a UInt64. This is the case
  where the ascription would change typing; it needs the typed numeral (below).
* `let a : UInt8 := 300; …`: nano has no UInt8. (`(300 : UInt8)` in any form is still rejected.)
* `let k : Nat := 3`, `let b : Buf := bnew`, `let o : List UInt8 := …`, `let (a, b) : UInt64 × UInt64 := …`,
  `let a : (UInt64) := …`: only the type `UInt64` on a single name is handled.
* `let a : UInt64 := (match … )`: a parenthesised match is an operand of `|||` after the rewrite, and nano rejects a
  let (a desugared match) as an operand.

`Testing/nano/v2self/fuzz/asc_fuzz.py DIR SEED N`: random let chains with ascriptions (mostly `UInt64`, some wrong
types and some Buf / list values on purpose) against Lean's verdict and `#eval`. It also does the rewrite itself, in
Python, and requires the compiled code of the ascribed text to equal the compiled code of the rewritten text
(RISC-V and ARM). main_checks runs 150 programs (fixed seed) in the `fuzz_lean` step: 54 accepted with an ascribed
let, 31 narrow, 0 FAIL. One longer run (seed 777, 2000 programs): 674 accepted with an ascribed let, 439 narrow,
0 FAIL, 5 base gaps (next section).

## Found on the way: a gap that is on green already (not from this change)

    def m ( x : List UInt8 ) : List UInt8 := let v0 := 1 ; let v1 := rd x 1 >>> 42 ; put ( put [ ] v0 ) v1

The compiler at 52b8f82f accepts this (output `[1, 0]`). Lean 4.35.0-rc3 rejects it: `put [] v0`, "`v0` has type
`Nat` but is expected to have type `UInt64`". The shift in the second let value makes Lean default the still open
numeral `v0` to Nat before `v0` meets its UInt64 use. NumSpec has rules for a shift and a numeral inside one operator
tree (`reach`, M12) and for late slots (`lateOk`), but not for a numeral-bound slot whose first UInt64 use comes after
a later let value that holds a shift. The fuzz hit it 5 times in 2000 programs (one of them has no ascription at
all). asc_fuzz prints such a case as "base gap" and does not count it: a gap counts against the ascription only if
Lean accepts the rewritten text. Not fixed here (NumSpec is trusted and not this task's area); reported to the
coordinating session.

## Files

| file | change |
|---|---|
| `Nano/Lexer/DsSpec.lean` (trusted) | `ZERO`, `ascHead`, `asc`, `ds1`; `ds` = `frame`, then `ds1` (= `asc`, then `ds0`) |
| `Nano/Lexer/Dsg.lean` (compiler source) | `t23` prescan (`t24`: `: UInt64 :=`), `t25` the rewrite loop, `t26` pushes `||| 0`, `t27` = prescan, rewrite, `t20`; `t10` calls `t27` instead of `t20` |
| `Nano/Lexer/AscSound.lean` (new) | `asc_noAsc` (no ascribed let: unchanged), `asc_len`, `t23_sound`, `t25_sound`, `t27_sound`, and the stage theorem `t10_sound` (moved here from DsSound, same statement) |
| `Nano/Lexer/DsSound.lean` | `t10_sound` moved out; nothing else |
| `Nano/Lexer/DsTok.lean` | `asc_tok` (the rewrite keeps the token buffer well formed), `ds1_tokWF`; `ds_id` takes one more hypothesis (`noAsc`) |
| `Nano/Main/SelfC.lean`, `Nano/Expr/SelfSrc.lean` | `noAsc_C`, `noAsc_CE`: the compiler's own text has no ascribed let (kernel `decide`) |
| generated | `self_S*`, `B2.bin`, `B3.bin`, `GA_arm.bin`, `Cert/*`, `SrcLink/*`, `CData`, `LeanC`, `generated.sha256` |
| tests | `widen_probe.py` (+50 probes), `asc_fuzz.py` (new), `main_checks.sh` (one line in `fuzz_lean`) |

The stack of open lets in the code is one word: a leading 1, then one bit per open let, the innermost lowest
(`AscSound.encN`). More than 61 open lets (a let in a let value, 62 deep) are rejected by the code; the spec has no such
limit. That is allowed: the stage theorem is soundness only (what the code accepts is what the spec says).

No Spec/ file, no headline statement, no axiom list changed. The proofs use `propext`, `Classical.choice`,
`Quot.sound`.

## Not done (row #19 stays partial)

1. **`(n : UInt64)` on a numeral.** Same route: `( n : UInt64 )` → `( n ||| 0 )`. It would be accepted wherever the
   numeral is a UInt64 anyway (`a + (5 : UInt64)`), and rejected in a fuel position, as Lean does. It would NOT accept
   NN-2's `(7 : UInt64) + (b <<< 3)`: after the rewrite the `7` is still a numeral left of a shift, which NumSpec
   rejects (Lean defaults it to Nat first). Size: small (one more pattern in `asc` / `t25`, the prescan, the proofs).
2. **`([] : List UInt8)`.** Plain erasure to `([])` is right here: nano's `[]` is always a `List UInt8`. Small.
3. **An ascription that changes typing**: `(7 : UInt64) + (b <<< 3)`, `let a : UInt64 := 5; if a == 5 …`. This needs a
   typed numeral (or a typed let) in the AST: a flag on `Nd.const` / `Nd.letE` or a new token, a demand-1 rule in
   NumSpec (`letG`, `col`), the parser code (`Par1`) and the ParInv* / NumP* proofs. Still the multi-day item of
   FRONTNARROW §3.
4. `let x : T :=` for `T` other than `UInt64` (`Buf`, `List UInt8`, `Nat`, pairs), and a type on a pair pattern. For
   `Buf` and `List UInt8` there is no cheap witness like `||| 0` (no operator that is the identity on them); these need
   the parser to compare the declared shape with the value's (`ParSpec.tyShape`), i.e. the parser route.
5. Newline-separated lets are another session's work (FE-LETNL); the rewrite needs the `;` token, however it is
   produced.

## Numbers

Gate: `ROOT=1 X86=1 ARM=1 ARM_JOBS=2 Testing/scripts/main_checks.sh` (4 cores, 15 GB), 91 min, no FAIL.

- generated: PASS (225 files as recorded). spec: PASS (16 files match FROZEN).
- joint: PASS (8 finals, the 3 standard axioms). leanchecker Joint, JointLean: PASS (910 s). nocap: PASS.
- bridge: PASS. close_e2e: PASS (16/16). prelude: PASS. prelude_reexport: SKIP (no `leanexport` on this box).
- arm: PASS (2110 s; JointCloseDM, nano_theorem_dm 3 standard axioms, leanchecker).
- x86: PASS (659 s). rv: PASS (nano_theorem_rv, pinned 77 axioms, leanchecker).
- root: PASS (8 theorems, axioms as pinned; full root build incl. the Tests modules below).
- selfhost: PASS (B3 = B2, ARM fixpoints, cross matrix).
- fuzz_lean: PASS (asc_fuzz seed 20261203: 150 programs, 54 accepted with an ascribed let, 31 narrow, 0 FAIL).
  fuzz_qemu, fuzz_j, mathlib, leanc: PASS. nk_lean: SKIP (not in this tree).
- Extra, outside the gate: asc_fuzz seed 777 N=2000: 674 accepted, 439 narrow, 5 base gaps, 0 FAIL;
  regress_fuzz.py -n 150 against the 52b8f82f binaries: 0 regressions.

Build time, Main cold (`rm -rf Main/.lake/build; lake build Joint JointLean`, packages already built, 4 threads):
base 52b8f82f 446 s, this branch 435 s. No slowdown. AscSound itself builds in about 1.3 s.

Sizes: B2.bin 609,692 -> 617,888 bytes; GA_arm.bin 614,908 -> 621,296 bytes.

Root-only test modules touched because the compiler source gained 5 defs (t24, t23, t26, t25, t27, ids 76..80):
`Nano/Tests/SelfInQuiet.lean` (push-free list: ids >= 76 shifted by 5, t24 and t23 added, 250 defs),
`Nano/Tests/SelfInPath.lean` (ids shifted; two new steps for the empty input: t23 says "no ascription", t27 hands
over to t20), `Nano/Tests/MainWitness.lean` (imports AscSound, where `t10_sound` now lives).
