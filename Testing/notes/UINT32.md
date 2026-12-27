# UInt32 (FEATURE_BLOCKERS #12): what landed, what did not

**2026-12-27: steps after 1a are CANCELLED as planned work.** UInt32, UInt8/16 and Int64 go through the proof tool of
`keep_round1_trialexport` (Testing/notes/TRIAL_EXPORT.md there) with no change to nano. This page stays as the reference in case the
text front end ever needs UInt32 natively; then start with the mask node below, not with the shift pair.

Branch `keep_round1_uint32`. Status: **stage 1a only**. The reference grammar knows `UInt32`; the compiler does not
accept it yet.

## What is in

* **Reference grammar (`Nano/Parser/ParSpec.lean`, trusted).** `UInt32` is a scalar type (one word, shape
  `Sh.un .w32`). The parser types every expression, so it knows which operators are 32-bit, and lowers them to the
  existing 64-bit nodes. No new IR node, no new J instruction, `Sem` and all back ends untouched.
  * `+ - *`: the 64-bit op, then a mask (`<<< 32 >>> 32`). `/ % &&& ||| ^^^`: the 64-bit op, no mask needed
    (operands are already below 2^32; `/ 0 = 0` and `a % 0 = a` are the 64-bit rules, same as Lean's).
  * `<<< n`, `>>> n`: the amount is `n &&& 31` (Lean: `n % 32`); `<<<` is then masked. The amount must be a numeral.
  * `<` and `==` in `if`: the 64-bit comparison (both sides are below 2^32).
  * numerals: a numeral next to a UInt32 operand (or as a UInt32 argument or result) is a UInt32 and must be `< 2^32`.
  * conversions `toU32 : UInt64 → UInt32` (low 32 bits) and `toU64 : UInt32 → UInt64`. They are ordinary names: a
    local or def called `toU32`/`toU64`/`UInt32` wins, as in Lean.
  * UInt32 and UInt64 never mix without a conversion; prims (`rd`, `put`, …) take UInt64 only.
* **Proofs.** Everything that depends on the grammar builds again (`lake build Joint JointLean`, 962 jobs): the
  parser's own proofs, the C-run proofs, the Expr emitter and the bridge. Headline theorems are unchanged in text.
* **Emitter (`Nano/Expr/ExprSpec.lean`).** `emitAllL` refuses a def with a UInt32 in its signature, and a body using
  the conversions does not type, so `emitXs` refuses every program that uses UInt32
  (`Testing/nano/uint32/emit_reject.lean`). No Denotes statement is made about UInt32.
* **Bridge.** The shape has a stand-in Expr type (`UInt8`, never emitted) so the "read the shape back from the type"
  lemmas stay unconditional, and `ite` equations at that shape are generated like the pair ones (`itRK`,
  `closeName` accepts the suffix `u32`).
* **Tests.** `Testing/nano/uint32/u32_diff.py`: 37 defs (every operator, shifts by 0/1/31/32/33/63/64/65, numerals
  0 and 2^32-1, division and remainder by 0, wrap-around, conversions) on 24×24 input pairs including 0, 2^31,
  2^32-1: lexer → desugar → `refParse` → `NumSpec` → `Sem` gives the same 21312 values as Lean's own `UInt32`.

## What is not in

1. **The compiler (C, `Par1`) still rejects `UInt32`.** So no RISC-V/ARM/x86 code and no qemu test exists. The
   parser proof is one-directional (C accepts ⇒ the grammar agrees), so this is sound. Stage 2: teach `Par1` the
   same typing, regenerate the self-hosted sources, re-prove the C-run lemmas (their invariant `Sh.nnt` currently
   says "no UInt32").
2. **No Denotes link.** Stage 1b: emit Lean's own `UInt32` terms, value/shape in the bridge, and `UInt32` in the
   pinned prelude (`Testing/denotes_real` Tiny*; needs `leanexport`, not installed here).
3. **`UInt8`, `UInt16`.** The grammar is written over a width type (`UW`), so they are one constructor each once 1
   and 2 are done.

## Known gaps in the grammar (fix before stage 2)

* **Accepts one family that Lean rejects.** `NumSpec` (the trusted numeral check) looks at the lowered tree, where a
  mask hides a numeral. `def a (p q : UInt32) : UInt32 := (p - 1) + (q <<< 3)` is accepted; Lean rejects it (it
  types the `1` as `Nat`, rule M12; the UInt64 version is rejected by `NumSpec` as it should be). No wrong value is
  produced (Lean gives the program no meaning), and no compiler path accepts it today. Fix: `NumSpec` must see the
  typed tree (or the mask must be a node it can look through without confusing it with a user's `<<< 32 >>> 32`).
  Other `NumSpec` shape rules that look for literals (`wl`, `lateOk`) need the same review.
* **Rejects more than needed.** `toU32 1` (a numeral under the conversion) is refused by `NumSpec`; an `if` branch
  that is a bare numeral does not take the other branch's UInt32 type (so `if x == 0 then 0 else …` at UInt32 is
  refused; write an expression of that type). The second was dropped because it broke the tail-call lemma.

## The mask must become a node of its own (test only, nothing in the compiler or the grammar changed)

`<<< 32 >>> 32` as the mask does not work with `NumSpec`: a shift is special there, more so with the rule of keep_round1_strictgaps
(any shift can turn a pending numeral into a Nat). Valid programs are rejected, and a few invalid ones accepted. Proposal:

* primitive 10: the mask of a UInt32 operator. `NumSpec` runs on the program with these nodes removed (`unmask`); no rule changes.
* primitive 11: the conversions `toU32` / `toU64`, an ordinary primitive for `NumSpec`.
* Both mean `x mod 2^32` in `Sem`. Two numbers are needed because only the first may be looked through: `(p - 1) + toU32 z` has a
  typed operand, `(p - 1) + (q <<< 3)` must be seen as a shift. A shift amount is written as the constant `n % 32`.

Test: `python3 Testing/nano/uint32/mask_probe.py WORKDIR NUMSPEC N SEED`, with 1a's grammar, NUMSPEC from keep_round1_strictgaps
(@ af27f203), Lean 4.35.0-rc3, N = 800, seeds 1 to 4. Accepted programs are also run on 12 inputs (Sem against Lean).
"wrong" = accepted where Lean rejects, or a different value.

| programs | valid in Lean | shift pair: accepted | number rule rejects | wrong | mask node: accepted | number rule rejects | wrong |
|---|--:|--:|--:|--:|--:|--:|--:|
| listed cases of the plan | 8 | 4 | 4 | 1 | 8 | 0 | 0 |
| literal-only operands | 20 | 4 | 3 | 0 | 7 | 0 | 0 |
| nested masks | 6 | 4 | 2 | 0 | 6 | 0 | 0 |
| UInt32 beside UInt64 | 7 | 4 | 3 | 0 | 7 | 0 | 0 |
| shifts of UInt32 | 13 | 10 | 0 | 0 | 10 | 0 | 0 |
| conversions | 8 | 6 | 2 | 1 | 8 | 0 | 0 |
| tuples, calls, loops, match | 7 | 5 | 0 | 0 | 5 | 0 | 0 |
| 3,200 generated | 2,313 | 1,499 | 342 | 8 | 1,770 | 71 | 0 |

* The 71: the same programs written with UInt64 only are rejected by the number rule too, all 71. UInt32 adds no rejection there.
* No program is accepted with the shift pair and rejected with the node.
* What is left is 1a's grammar, not the number rule: 472 of the 2,313 valid generated programs (20 %). From the hand-written cases: a
  bare numeral branch (`if p < q then 0 else q`), numeral-only operands (`p + (1 + 2)`), a let-bound numeral used at UInt32
  (`let k := 5; p + k`), a variable shift amount (`p <<< q`), a numeral ≥ 2^32. All are rejected, none gets a wrong meaning.

## Checks

See the report in the session; `Testing/scripts/main_checks.sh` results are listed there.
