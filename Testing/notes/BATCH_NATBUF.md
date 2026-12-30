# BATCH_NATBUF: `Nat` (part 3a), enums and `Bool`, and `Buf` fields, merged

Branch `keep_round1_batch_natbuf`, 2026-12-28. Real merges of `7575fd14` (structures, enums, `Bool`, `==`, type records, the proof tool), `ba070f0f` (`Buf` and `List UInt8` fields)
and `fd72956b` (`NAT_STEP3.md`, part 3a).

**No rule, no code and no proof of the compiler was changed by hand for the merge.** Git merged the sources; only generated files conflicted, and they were made again: `B2.bin`, the certificates,
`SrcLink`, `CData`, `LeanC`, the list in `SelfInQuiet`, the ARM binaries, `stages.txt`.

One line of the proof tool was missing, and the gate step `proofgen` found it: `Testing/trialexport/TextFast.lean` holds a fast copy of the layout rules, proven equal to `LaySpec`. The branch with
`Buf` fields gave `LaySpec.word` a rule for `UInt8` and did not update the copy, so the proof of equality no longer built (on `ba070f0f` the copy lacks the line too). Git shows no conflict for this.

## Where the features meet

| | what stops a mistake | result |
|---|---|---|
| a `Nat` where a `UInt64` belongs, also in a field, inside or outside a `let` | the parser's types | refused |
| a `Nat` or a `UInt64` where an enum or a `Bool` belongs, and the other way round | the types stage: an enum has its own type code. For it a `Nat` and a `UInt64` are the same (code 1), so a `Nat` for a `UInt64` is left to the parser | refused |
| a field of type `Nat` | the types stage | refused, although it is valid Lean. So a type record never has a `Nat` |
| `match n with …` on a `Nat` with an enum, a structure or a `Bool` as result; loops with such states | | works |
| `let k : Nat := …` | the types stage or the lexer stages | refused, valid Lean; as before |

## The test: `Testing/nano/crossnative` (gate step `crossnative`)

`cross.py` makes programs that use all of these types at once: nested structures, `{ p with … }`, enums in structures, loops with up to four states of any type and the counter at any place.
Two in five have one value of a wrong type on purpose. Each program goes through the rules, through `B2.bin` (and its code is run), and through Lean.

| programs | Lean accepts | nano accepts | nano refuses, valid Lean | findings |
|--:|--:|--:|---|--:|
| 6,000 (seed 77, with fewer planted wrong types) | 4,803 | 4,109 | 694: 618 for a `Nat` field or `let k : Nat`, 43 ownership, 29 parser, 4 number rule | 0 |
| 1,500 (gate step) | 1,064 | 903 | 161: 137, 17, 7, 0 | 0 |

Three planted mistakes must be found, each time the step runs: `nat` (a `Nat` accepted as a `UInt64`), `word` (a `UInt64` accepted as an enum), `ctor` (a wrong number for a constructor).

## Measured

| | green `c134a4c6` | `7575fd14` | `ba070f0f` | this branch |
|---|--:|--:|--:|--:|
| `B2.bin`, bytes | 686,788 | 737,332 | 740,380 | **733,408** (limit 744,628) |
| instructions to compile `rv2arm.lean`, millions | 102.8 | 100.4 | 100.4 | 99.8 |
| the 23 kernels, millions | 237.7 | 235.0 | 235.0 | 234.4 |

(744,628 was an allowance of 140 KB for structures, enums and `Option`; no proof needed it. The owner dropped it on 2026-12-29: `selfhost_gate.sh` warns above 900,000 and fails above 1,048,000.)

`stages.txt` (3,757 refused texts): compared line by line with the common base and the three branches. Every line is what the one branch says that changed it; no two branches changed one line differently.

## The gate

Run with `GATE_STEPS` in two parts, because the first run was stopped at its time limit of two hours, in step `leanc`.

* Part 1, on `d09014c86`, passed: generated, spec, joint, nocap, bridge, close_e2e, prelude, selfhost, fuzz_lean, type_place, type_place_struct, numrule, structnative, enumnative, crossnative, stages,
  fuzz_qemu, varshift, fuzz_j, own, regress, mathlib, kernels, cleanstop. Failed: proofgen (the missing line above).
* Part 2, with that line, passed: generated, proofgen (fast), leanc, terms, probes. The steps of part 1 were not run again: the line is in the proof tool only.
* Not run: arm, x86, rv, the step root, leanchecker, prelude_reexport, fuzz_feat, regress_slow, nk_lean, `PROOFGEN=full`.

Two steps of `main_checks.sh` changed: `leanc` builds its large modules one after the other (together they need more than 15 GB), `mathlib` builds the modules of `bridge/` it needs.
