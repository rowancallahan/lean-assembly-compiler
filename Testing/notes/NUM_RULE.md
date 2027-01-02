# NUM_RULE: one simple rule for plain numbers

Branch `keep_round1_numfix`, 2026-12-27, Lean 4.35.0-rc3. Rule: `Nano/Parser/NumSpec.lean` (trusted). Code: `NumC.lean` (`C.u10`).
Proof that the code follows the rule: `NumSound.lean` (`u10_sound`). It replaces the old rule, which was wrong in at least nine ways.

## The rule

Lean decides late whether a plain number is a `Nat` or a `UInt64`. nano's parser reads the type off at once, so nano must refuse a program when it cannot be sure.

**Since NAT_STEP3.md part 3a the rule no longer knows `Nat`**: that `Nat` and `UInt64` never mix is now checked by the parser's types (`ParSpec`), and the rule only says when a
plain number may still wait for its type. Where this note speaks of a list of `Nat` variables, or of rule 4 as part of `NumSpec`, it describes the state before 3a.

1. A plain number is a `UInt64` where its type is known from outside: an argument, a def's result, a branch or the end of a `let` block there, a shift amount.
2. It is also a `UInt64` in an operator tree or comparison with an operand of known type, if no operand to its right contains a shift, a `let` or a `match`.
3. Everywhere else it is a `Nat`, at once: after `let k := 3`, `k` is a `Nat` for good.
4. `Nat` and `UInt64` never mix. No arithmetic on `Nat`, no `Nat` in a tuple.
5. A block (`let`, `match`) is accepted only where its type is known from outside.
6. `let v : UInt64 := match E with …` is refused if E contains an operator with a plain number as an operand (`b + 1`), or an `if` with one as a branch. Write `let s : UInt64 := E` first.

An `if` whose type is not known may have one plain-number branch. If that is the `then` branch, the `else` branch must not contain a shift, `let` or `match`.
The rule about the type of `[]` (`nilOk`) stays; since 2026-12-29 `let g := if c then f x else []` is accepted (`nilIf`): one branch is a variable, a call or a primitive, and no branch is a block or a tuple.

**A number may have its type written: `(8 : UInt64)`, `(3 : Nat)`** (since 2026-12-29, `AscSpec`). It counts as a call, so its type is known at once; it costs about 20 instructions where it is executed. This is the shortest way out where a number's type is not seen.

| | old | new |
|---|--:|--:|
| the rule (trusted), lines | 445 | 156, comments included |
| its code | 1,130 | 264 |
| its proof | 8,910 | 1,739 + 209 (`SlotsP`) |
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

## Tests against Lean, on the wired compiler

Step `numrule` of `main_checks.sh` (`Testing/nano/v2self/numrule/run.sh`) and more seeds. 0 wrong accepts and 0 wrong values in all of them.

| test | programs | accepted |
|---|--:|--:|
| dense, seeds 8, 91, 93 | 5,600 | 1,486 |
| mostly plain numbers | 5,600 | 1,177 |
| `order` | 5,600 | 1,517 |
| attacks (`attacks.txt`) | 156 | 84 |
| attacks of STRICT-GAPS | 235 | 195 |
| `base_gaps.txt`, must be refused | 13 | 0 |
| programs the old compiler accepted and Lean rejects | 85 | 0 |
| programs the old compiler accepted without a Lean term (TERM_CHECK.md) | 538 | 0 |

The rule's code gives the same verdict and the same list of `Nat` variables as the rule, in every program above.

**A test must be able to find a mistake.** My first version passed 7,000 programs and was still wrong. So the step plants two mistakes and fails if they are not found:
* rule 5 removed: 22 to 33 wrong accepts in 1,000 dense programs
* rule 2 without its left-to-right condition: 67 to 70 in 1,000 `order` programs. The dense mode finds 0 in 1,500, which is why the `order` mode exists.

The old rule gives 20 wrong accepts in 3,000 dense programs.

**`terms` step:** 6,810 defs, 0 different, the lower limits on the number of accepted programs unchanged.

**Oracle** (TRIAL-EXPORT's, proves values instead of comparing outputs): 5,000 dense programs (seeds 301, 302) and 992 programs made from them to show a wrong type as a wrong value: 2,061 proved, 0 different, 0 wrong accepts. 13 not tested: Lean itself
panics on `Nat.shiftl exponent is too big`. Of 996 older programs 867 are proved and 129 refused.

**Reviews by other sessions:** STRICT-GAPS: 955 probes and 236 attacks, 0 wrong. FE-UNARY (`-a`, `~~~a`, `UInt64.op`, `max`, `min`): about 2,000 texts, 0 wrong.

**A mistake on the way.** The first version accepted blocks that contain only numbers: `let k := (match 3 with | 63 => 3 | _ => 64); if k < 5 then 1 else 2`. All numbers are `Nat`, and Lean
rejects it. The old rule accepted this too, and so did a sentence in NAT_NATIVE.md, now corrected.

## What is lost (valid Lean, accepted by the old rule)

| set | accepted before | lost |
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

**One refusal that comes from nano, not from Lean** (`k > 2` after `let k := 3` was another one until `>` got its own code, `FE_GT.md`):
* `let k := 3; lp k a`: the parser gives `k` the shape of a `UInt64`, and a loop's counter must be a number or `len' x`. This was so before.

## After a Lean update

Testing/notes/LEAN_UPDATE.md.

## For authors of new syntax

Whoever adds syntax adds a row to `Testing/nano/v2self/numrule/grid.py` (scrutinee x form x place x use) and runs it: a new operator or comparison in S and U, a new block or binding in M and P.
Reason: the written type on a `let` came after the random tests were made. None of them put a `match` in such a let, and a wrong accept went through (rule 6).

## Rule 6: how it was found, and why rule 5 cannot be relaxed

    let v : UInt64 := match b + 1 with | 1 => b | _ => a; if 1 < v then 9 else b

Lean rejects this ("typeclass instance problem is stuck"): it postpones the match until the 1 has its type and meets `1 < v` while v's value is open. The compiler accepted it; no wrong
value was seen. The random test for the `Nat` prototype found it. `openP` refuses the let itself, whatever follows, so new comparisons need no change. It is a check of its own beside the types
(`C.u127`, proof `NumOpen.lean`); only programs with a typed let are looked at.

| test | before | with rule 6 |
|---|--:|--:|
| `grid.py`, 56,644 programs: wrong accepts | 2,160 | 0 |
| `blk.py`, seed 4, 6,000 programs: accepted | 1,658 | 1,382 |
| 3,252 fixed texts: accepted ones lost | | 0 |

**Do not try to accept untyped blocks** such as `let u := (match a with | 0 => b | _ => c); u + 1`, although everything in them is a `UInt64`. It was tried and given up. The idea was: a block counts as
`UInt64` if its scrutinees and results are certain by themselves. After three repairs `blk.py` still found 46 wrong accepts in 6,000 programs. The reason is this one:

    let v := (match b with | 1 => a | _ => b); let (p, q) := (b, a); if v < 5 then a else b

Lean rejects it, and accepts it without the unrelated `let (p, q)`. Whether v is a `UInt64` depends on Lean's order of work in the text around the block, so no test of the block alone can decide it.
At most 14 of 120 programs of fuzz_syntax and 12 of the 3,252 fixed texts were to be won.
