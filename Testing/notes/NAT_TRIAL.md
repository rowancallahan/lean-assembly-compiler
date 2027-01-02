# NAT_TRIAL: Lean's `Nat` and `Int` in nano, by stopping when a number does not fit

Branch `keep_round1_nattrial` (base `keep_round1_trialexport`, with f9a9a75 merged), 2026-12-27, Lean 4.35.0-rc3. Files in `Testing/nattrial/`.
Spec/, Nano/, Main/, bridge/ are unchanged. Numbers are measured here, on RISC-V code run by `nanorun`, unless marked E (estimate).

**Update (2026-12-27): the tool is merged into `Testing/trialexport/ProofGen.lean`** (its `nat` mode). `NatGen.lean`, `nprove.sh` and this folder's own Lean package are gone; the rules and
tests stay in `Testing/nattrial/`. The RISC-V instance of `RightOrStops` is built: `Testing/trialexport/join/`.

**Update (growing lists, `GROWING_LISTS.md` step 4):** a list is now full at 2^28 numbers, not 2^21, so the stop pushes 2^28 + 1 numbers. No machine of the theorems has the memory for them: **the stop is now status -1, when the work memory is full**,
and it takes longer the more memory there is (it fills all of it). Still never a wrong answer. A stop of its own in the compiler would be better; it is not built.

## Answer

**It works, without any change to nano.** A program may use Lean's `Nat` and `Int`. Each number is one 64-bit word. An operation whose exact result does not
fit runs into nano's existing capacity stop: status -2, output length 0. The theorem is about the user's own `m`, with Lean's unlimited numbers.
No run gave a wrong answer.

**What `RightOrStops` does NOT say: when a program stops.** A program that always stops would satisfy it too. That stops happen only when a number does not fit is
proved for the hand-made program only; for generated programs it is tested (below), not proved. MUST_FIX_NAT_64BIT.md stays open.

## The theorem

For the program's text `src`, two statements, with no hypothesis left about the text (the kernel now checks it, with TRIAL_EXPORT's f9a9a75):
* `CodeComputes src m`: the same statement as before, word for word.
* `RightOrStops src m` (new, in NatLemmas.lean; **on the owner's review list**). Every correctly started run does one of three things: it has too little
  memory and stops with -1; or `NoCap` fails and it stops with -2; or `m input` has at most 2^21 bytes and, if it fits the output block, the run ends with
  exactly `m input`. Its premise about the compiler is `CompileOutcome`.

**Why it cannot hide a wrong answer.** We prove: *whatever value a run below the capacity has, it is `m input`*. The overflow branch pushes 2^21 + 1 words, so no
run below the capacity gets past it. Without the check, the wrapped number would be such a value. Tried (`sab_hand.sh`): the hand-made program with one check removed
has no proof, and its code prints 0 where Lean prints 1. Also 8 damaged versions of the operations (`sab.sh`): their lemmas no longer check. Undamaged controls pass.

**The other direction.** For every program (`noCap_of`, NoStop.lean, 1,000 lines): if its Expr has a value on an input while no list it pushes to has 2^21
elements, `NoCap` holds. For the hand-made program (`NatProgProof.answers`): if the sum and the product of the input bytes are below 2^64 (they only grow, so then
all its numbers fit), the work memory is enough and the output fits, every correctly started run **ends with exactly `m input`**. A generated program would need its
own proof that it has a value; the tool does not make one. A program that builds long lists can reach the capacity without any overflow. Both stops are -2; the user
cannot tell them apart (`cases/Full.lean`).

**On a concrete target:** the RISC-V instance needs the Sail model, which this package does not have. `RightOrStopsRV.lean.proposal` is ready for a package that has both; its
proofs were checked with the target as a parameter, not against the real one.

## Tests

| test | result |
|---|---|
| hand-made program (sum, product, comparison), 166 inputs | 83 equal to Lean, 83 stops, exactly where the product is 2^64 or more |
| each operation alone, all pairs of 13 (`Nat`) or 14 (`Int`) edge values, with division by 0, negative divisors and -2^63 / -1 | 21 of 21 tests: the exact result, or a stop exactly when it does not fit |
| random `Nat` programs | 769 of 790 proved; 4,614 runs: 1,816 equal to Lean, 2,798 needed stops, 0 wrong, 0 needless stops |
| random `Int` programs | 713 of 730 proved; 4,278 runs: 1,715 equal to Lean, 2,563 needed stops, 0 wrong, 0 needless stops |
| ProofGen's own cases (structures, enums, narrow words) | 46 of 47; the same one fails as before (`Buf` field through projections) |

The random programs have values around 2^32, 2^63 and 2^64, and shapes such as `(a * b) / b` and `a + b - b`. A second evaluator, in Python, says whether a number leaves
the range on the evaluated path; a stop without that reason is an error. Of the 38 programs without a
proof, 37 have a constant that does not fit; for one (seed 40002) the kernel hits its recursion limit. Of the programs, 300 (150 of each kind) ran on
the final version, as did all other rows but the first; `leanchecker` accepts two generated proofs and the hand-made program's. Axioms: the 3 standard ones. Not run: ARM, x86, QEMU, `main_checks`.

**What the tool takes:** `+ - * / %`, comparisons, literals, conversions, `x.length`, `min`/`max`, `match n with | 0 | k + 1`, number fields in structures and `Option`, and
recursion of any shape tried: factorial, fib, gcd, log2, Ackermann. **`Int`** is two's complement in one word, not sign plus magnitude: a number stays one word, zero has one
form, and a comparison costs the same as for `UInt64`. `/` and `%` are Lean's: the remainder is never negative, `x / 0 = 0`, `x % 0 = x`.

## Costs

| instructions | `+` | `-` | `*` | `/` | `%` | `if a < b` |
|---|--:|--:|--:|--:|--:|--:|
| UInt64 | 16 | 16 | 16 | 19 | 16 | 20 |
| Nat | 61 | 45 | 79 | 19 | 16 | 20 |
| Int | 90 | 90 | 319 | 115 | 140 | 20 |

* Code per use: 56 bytes for a checked operation (a call), 72 to 84 for a plain one. Once per program: the stop 616 bytes, `Nat` `+` 256, `*` 620, `-` 220; all of `Int` about 6 KB.
* A loop round costs 63 instructions instead of 27, because of a hidden counter.
* An overflow stop takes 58.7 million instructions, because it fills 2^21 words: 0.47 s on `nanorun`, roughly 0.05 s on a 1 GHz core (E). It needs between 16 and 24 MB of
  work memory; with less, the run stops with -1 instead.

## Where nano still differs from Lean

Stops although Lean gives an answer:
1. any intermediate `Nat` of 2^64 or more, or `Int` outside -2^63 .. 2^63 - 1, even if the result is small: `(a * b) % 10`. A `Nat` from 2^63 on cannot become an `Int`;
2. a `let` that overflows but is never used (nano computes it, Lean's value does not need it);
3. recursion deeper than the work memory allows (-1).

Refused at compile time, with a clear error: a constant that does not fit; `^` with variables; `&&& ||| >>> <<<` on `Nat`; `for`; `match` on `Int`'s constructors; `length` of a `Buf`.

**Proposal for MUST_FIX_NAT_64BIT.md** (I did not edit it).
* Its rules 1 to 4 (every operation checked, -2 and no output, the same stop in `Sem`, Lean's `/ % -`): **met**, for programs that go through this tool.
* The companion theorem required before merging: exists (Main/CleanStop.lean); `RightOrStops` adds Lean's own `m`. The RISC-V instance is still to be built.
* "Closed when" 1 (tests to 2^128 with no stop): **open**. 2 (no `Nat`/`Int` operation can cause `Stop.cap`): **open**, this trial relies on that stop. 3: **open**, follows from them.

## Changes to ProofGen, by purpose (for the merge)

1. **Relation:** `Ev` becomes `PEv` ("every value below the capacity is v"; Res.lean, same rule names and argument order). CapEv.lean, generated from Correct.lean, links it to `Sem`.
2. **Types:** `Nat` and `Int` are words (`eN`, `eI`); `ty`, `natLit`, `intLit`, `cond`.
3. **Operations:** calls of Helpers.nano (`natBin`, `libCall`, `libRows`, `haslib`, `hasint`); conversions (`natConv`, `intConv`).
4. **Recursion:** every recursive def gets a counter from 2^64 - 1 down, at 0 the stop. This replaces the fuel loop.
5. **`match` on a `Nat`:** a test for 0 and `n - 1` (`natCase`).
6. **Kernel speed:** steps of a `match` are proved with the arms as variables (`stepEq`); otherwise the kernel may compute large numbers in unary. Useful for ProofGen too.
7. Only the mode `gen`; the final theorem has both statements.

## Next

1. Owner: the wording of `RightOrStops`. (Decided: the 64-bit limit is fine for now and must be lifted later.)
2. Merge the tool into ProofGen, and build the RISC-V instance.
3. Have the tool also prove the other direction, with "every number fits" as the hypothesis. Cheaper loops: no hidden counter where the recursion already counts a `Nat` down.
