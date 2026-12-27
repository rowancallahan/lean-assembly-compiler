# FE_PROP: `=` `≠` `≤` `≥` `∧` `∨` `¬` in `if` conditions

Branch `keep_round1_propcond`. Why: of 50 natural programs, most refusals were spelling, and these are the forms Lean users write most.
Specification: `Nano/Lexer/PropSpec.lean`; code: `C.t138`; proof: `PropSound.lean` (the pass), `DsTok.lean` (`props_tokWF`, `props_id`), `Lex2Sound.lean` (the lexer).

## What nano accepts now
`if a = b`, `a ≠ b`, `a ≤ b`, `a ≥ b`, `p ∧ q`, `p ∨ q`, `¬ p`, also in `else if`, in conditions inside operands, and next to the old spellings (`¬ a == b`, `!(a = b)`, `a = b && c = d`).

## How
The lexer has a token for each. One pass over the token words, in place and before every other stage, turns them into `==` `!=` `<=` `>=` `&&` `||` `!`.
Lean gives each pair the same strength, so this is a change of spelling only: `¬ a = b` is `¬ (a = b)`, `a = b = c` is an error, `∧` binds tighter than `∨`. Parser, number rule, emitter, back ends: unchanged.
FEAT_COMPARE.md did not say why these forms were left out, and no obstacle turned up.

## The two traps (Lean refuses, a plain change of spelling would accept)
1. **Mixtures.** `&&`, `||` group to the left, `∧`, `∨` to the right, so `a = b && b = c ∧ a = c` does not parse; `a = b ∧ b = c && a = c` does. nano refuses every condition with connectives of both kinds,
   also the ones Lean accepts. `=` with `&&`, or `==` with `∧`, is no mixture. The memory of the kind starts anew at each `def` and at each `if` outside parentheses, so two `if`s of a def may differ,
   but two `if`s inside parentheses count as one condition if they are in the same def with no `if` outside parentheses between them.
2. **`a=~~~b`** is an error in Lean, because `=~` is one token there; `a = ~~~b` is fine. nano's lexer has the token too, and refuses it. No other token of Lean that starts like one of the new ones
   (`=/=` `=?=` `=<<` `∧ₑ` ..) can be an accepted nano text.

## The term
nano's term for `a = b` is the one of `a == b`, not Lean's own (`instDecidableEqUInt64`, `instDecidableAnd`, ..): Lean's instances would need new cases in the emitter and its proofs.
`terms` proves both sides equal in the kernel, with the rules it had. `emitXs_of_compile` needed no new proof.

## Number rule
Lean types the numbers around `=` `≠` `≤` `≥` as around `==` and `<=` (all shapes of `dense.py`, both modes, and the attack lists in both spellings: no difference).
One exception, waiting for the rule-5 fix (`keep_round1_rule5`): after `let v : UInt64 := match b + 1 with ..`, Lean refuses `v = 1`, `v ≤ 1`, as it does `v < 1`, but takes `v == 1`.
The fix refuses that `let` itself, so nothing is needed here. Until then: `fuzz/feat_hand/known/typed_let_prop.txt`, 6 programs, in the step `known_gaps`.

**With `Nat`.** The tokens would work unchanged: `a ≤ b` is `LE.le` for both types, and `(a ≤ b) = ¬ (b < a)` holds on `Nat`. But `cmpDs` turns `>` and `≤` into `<` with the operands xor-ed with 2^64 - 1,
which is wrong for a `Nat`; a `Nat` comparison needs swapped operands there, for the old spelling as much as for the new one.

## Narrow (Lean accepts, nano refuses)
Mixtures; a doubled group `((a = b))`; `(a = b) = (c = d)`; `if h : a = b`; `↔`, `→`, `True`, `Not`, `And`, `/\`, `\/`, `decide (a = b)`; a condition as a value (`let c := a = b`). None of these is new.

## Size and tests
C: +2 defs (453), code 576,304 -> 580,224 bytes (+3.9 KB).
* `fuzz/prop_probe.py` (step `fuzz_lean`): 280 texts, 125 accepted with Lean's output, 0 findings. In a comparison by hand, the accepted ones gave the same machine code as their old spelling.
* `feat_fuzz.py`: feature `prop`, also in `mix` and `lit`: 710 programs and mutants, 0 findings. Random conditions with and without blanks: 4,890, 0 wrong accepts.
* `numrule/dense.py`: half of the programs in the new spelling: 4,200 programs (dense and order), 0 findings; each attack in both spellings.
* `terms` fast: 10,441 defs, 0 different. Fixpoints on RISC-V, ARM and x86.
