# NUM_RULE: one simple rule for plain numbers

Branch `keep_round1_numfix`, 2026-12-27, Lean 4.35.0-rc3. Rule: `Nano/Parser/NumSpec.lean` (trusted). Code: `NumC.lean` (`C.u10`).
Proof that the code follows the rule: `NumSound.lean` (`u10_sound`). It replaces the old rule, which was wrong in at least nine ways.

## The rule

Lean decides late whether a plain number is a `Nat` or a `UInt64`; nano always computes with `UInt64`. So nano must refuse a program when it cannot be sure.

1. A plain number is a `UInt64` where its type is known from outside: an argument, a def's result, a branch or the end of a `let` block there, a shift amount.
2. It is also a `UInt64` in an operator tree or comparison with an operand of known type, if no operand to its right contains a shift, a `let` or a `match`.
3. Everywhere else it is a `Nat`, at once: after `let k := 3`, `k` is a `Nat` for good.
4. `Nat` and `UInt64` never mix. No arithmetic on `Nat`, no `Nat` in a tuple.
5. A block (`let`, `match`) is accepted only where its type is known from outside.

An `if` whose type is not known may have one plain-number branch. If that is the `then` branch, the `else` branch must not contain a shift, `let` or `match`.
The rule about the type of `[]` (`nilOk`) stays.

| | old | new |
|---|--:|--:|
| the rule (trusted), lines | 445 | 158 with comments |
| its code | 1,130 | @CODE@ |
| its proof | 8,910 | @PROOF@ |
| the Expr emitter `Emit.lean` | 704 | 562 |
| compiler B2, bytes | 804,504 | 697,244 (-13 %) |
| self_X, bytes | 889,984 | 782,724 (-12 %) |

It is one pass over the def, in source order. It also returns which variables are `Nat`; both Expr emitters take that list, and the later `Nat` pass can grow from it.
One list per def is enough because every variable has its own slots: proved, `ParSpec.refParse_slots` (`SlotsP.lean`).

## Why it is sound (an argument, not a proof)

1. A wrong meaning needs a number that nano computes as a `UInt64` and Lean as a `Nat`, or the reverse.
2. Lean never converts between `Nat` and `UInt64` by itself. So if Lean accepts, both sides of each operator, comparison and `if` have one type.
3. Case 1: Lean elaborates the number with the expected type `UInt64`. It cannot become a `Nat`.
4. Case 2: Lean gives the whole operator tree the type of its typed operand. The only danger is that the number is made a `Nat` earlier. Lean does that when it reaches a shift, a `let` or a `match`
   while the number is still open, and it works from left to right. Rule 2 excludes these to the right of the number.
5. Case 3: nano says `Nat`. If Lean says `UInt64` instead, then some later use forces it, and the same use meets a `UInt64` in nano too, which rule 4 refuses.
6. A `Nat` in nano is only compared, chosen or copied, never computed with. Below 2^64 a comparison gives the same answer for the word and the `Nat`.
7. A block's type may stay open in Lean after nano has read it. Rule 5 leaves no such block.
8. Weak points: point 4 describes Lean's elaborator from its behaviour, not from a proof, and it must be checked again for each Lean version. The desugar stage changes the tree before the rule sees it.

## Tests against Lean

| test | programs | accepted today | new rule | wrong accepts, new rule | wrong values |
|---|--:|--:|--:|--:|--:|
| dense mode, 2 seeds, with mutants | 14,000 | 5,059 | 3,771 | 0 | 0 |
| dense mode with mostly plain numbers, 2 seeds | 11,000 | 2,935 | 2,282 | 0 | 0 |
| `MODE=order`, aimed at rule 2, 2 seeds | 13,000 | 3,886 | 3,700 | 0 | 0 |
| the 10 probes of `base_gaps.txt` (7 causes) | 10 | 10 | 0 | 0 | |
| hand-made attacks (`attacks.txt`) | 152 | 93 | 82 | 0 | 0 |
| `strictgaps` probes | 611 | 235 | 80 | 0 | |

Where both rules accept, nano's terms are identical, in every test.

**Can the tests find a mistake?** Three controls, because my first version passed 7,000 programs and was still wrong:
* Today's rule: 20 wrong accepts in 3,000 dense programs.
* Rule 5 removed: 39 wrong accepts in 1,500 dense programs.
* The left-to-right condition removed: **0 in 1,500 dense programs**, so the dense mode hardly tests rule 2. I wrote `MODE=order` for it: 44 in 800.

**Oracle** (`oracle.py` on `keep_round1_trialexport`), on 866 programs the new rule accepts: for 696, Lean's kernel accepts a proof that nano's program computes Lean's function on every input. The other 170 were not tested,
because that branch has an older nano that rejects them, almost all for syntax it does not know. No difference, no wrong accept.

**`terms` step (fast)** with the new rule: 1,594 programs, 5,831 defs, 0 different terms, 0 programs that Lean rejects; self-test passes. **But the step fails (exit 1):** in four sets fewer programs are accepted than its floor,
90 % of the old count: `fuzz-nanogen` 50 (floor 60), `lit_probe` 237 (280), `layout_probe` 37 (43), `fuzz-feat` 73 (81). That is the rule being stricter. The floors must be lowered in step 2.

**Two mistakes on the way.** The first version accepted blocks that contain only numbers. The second seed of 7,000 found `let k := (match 3 with | 63 => 3 | _ => 64); if k < 5 then 1 else 2`: all numbers are
`Nat`, and Lean rejects it. **Today's compiler rule accepts this too: an eighth cause, not in `base_gaps.txt`.** It also refuted a sentence in NAT_NATIVE.md, now corrected there.

## What is lost (valid Lean, accepted today)

| set | accepted today | lost |
|---|--:|---|
| probes, examples, kernels, natural kernels | 440 | 3: `p091`, `p092` (`let v := 5; v + a`), `p258` (`let v := match a with …; …`) |
| nano's own source | 495 defs | 4: `s3`, `l13`, `v94`, `v133` |
| the valid neighbours in `tuplit.txt` | 13 | all 13 |
| `strictgaps` probes, made to sit at the border | 235 | 155 |

Most likely to annoy a user:
* `let v := if c then 0 else 1; f v`. This flag idiom is in two of the four defs of nano's source (`l13`, `v94`).
* `let v := match a with | 0 => b | _ => a; v + 1`.
* `let k := 3; a + k`.

**Writing the type fixes these: `let v : UInt64 := …`.** nano's own four defs use the constants `k0`, `k1`, `k14` and one small def instead.

In the fixed test sets, 497 valid Lean programs are refused by the rule. The old rule refused 408 of them too, most because they compute with
numbers only (`3 - 5` is `Nat` arithmetic in Lean, 0, and would be 2^64 - 2 in nano). **89 are new losses; a written type fixes 79.** It does not help the other 10:
* a pair with plain numbers out of an `if` or `match`: `let (p, q) := (if a < b then (0, 0) else (1, 1)); p` (6)
* `match 7 with | x => x + b` (4)

The list is `Testing/nano/v2self/numrule/refused.txt`, made by `refused.py`. The `terms` step reports its length, checks that nano still refuses these programs, and tests them with the written types.

**Two refusals that come from nano, not from Lean:**
* After `let k := 3`, `k < 5` and `k >= 3` pass, but `k > 2`, `2 <= k` and `3 > 2` do not. The desugaring writes `a > b` as `(a ^^^ M) < (b ^^^ M)`, M = 2^64 - 1, to keep the order of the
  operands (`DsSpec.cmpDs`), and rule 4 allows no operator on a `Nat`. `^^^` would be safe there (it gives the same value below 2^64), but then both Expr emitters and their proof must
  write a `Nat` xor. Do it together with `Nat` itself.
* `let k := 3; lp k a`: the parser gives `k` the shape of a `UInt64`, and a loop's counter must be a number or `len' x`. This was so before.

## Step 2, after approval

Change nano's four defs, write the rule's code and its proof, then delete the old rule (445 lines of rules, about 1,130 of code, about 8,900 of proof).

Rerun: `Testing/nano/v2self/numrule/dense.py` (its header has the modes). `check.lean` needs `Nano.Parser.NumLoc`, `Nano.Expr.ExprSpec` and `Nano.Main.SemCore` built.
