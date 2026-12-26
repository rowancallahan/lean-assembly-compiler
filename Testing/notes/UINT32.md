# UInt32 (FEATURE_BLOCKERS #12): what landed, what did not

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

## Checks

See the report in the session; `Testing/scripts/main_checks.sh` results are listed there.
