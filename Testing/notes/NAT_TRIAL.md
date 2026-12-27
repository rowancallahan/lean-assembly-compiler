# NAT_TRIAL: Lean's `Nat` and `Int` in nano, by stopping when a number does not fit

Branch `keep_round1_nattrial`, base `keep_round1_trialexport` @ 6489badd, 2026-12-27, Lean 4.35.0-rc3. Files in `Testing/nattrial/`.
Spec/, Nano/, Main/, bridge/ are unchanged. All numbers are measured here, on RISC-V code run by `nanorun`, unless marked E (estimate).

## Answer

**It works, without any change to nano.** A program may use Lean's `Nat` and `Int`. Each number is one 64-bit word. An operation whose exact
result does not fit runs into nano's existing capacity stop: status -2, output length 0. The final theorem is about the user's own `m`, with Lean's
unlimited numbers. No run gave a wrong answer.

This does not close MUST_FIX_NAT_64BIT.md: programs still stop where Lean has an answer (list below).

## The theorem

For the program's text `src`, the tool proves two statements:

* `CodeComputes src m`: **the same statement as before**, word for word. If the run does not hit the capacity (`NoCap`) and has enough memory, it ends with `m input`.
* `RightOrStops src m` (new, NatLemmas.lean; **the owner should read it**). Every correctly started run does one of three things:
  it has too little memory and stops with -1; or `NoCap` fails and it stops with -2; or `m input` has at most 2^21 bytes and, if it fits the output
  block, the run ends with exactly `m input`. Its premise about the compiler is `CompileOutcome`, which exists for the targets; I have not applied it to one here.

**Hypothesis that stays**, as in TRIAL_PROOFGEN: for a text above 800 bytes, "nano's front end reads this text as this table" is assumed, not proved.
That is nearly every program with `Nat`, because the checked operations are part of the text.

**Why it cannot hide a wrong answer.** We do not claim that nano's table computes `m` on every input; that is false on overflow. We prove: *whatever value
a run below the capacity has, it is `m input`*. The overflow branch pushes 2^21 + 1 words, so no run below the capacity gets past it. If a check
were missing, the wrapped number would be such a value, and the proof would fail. Tried: 8 damaged versions of the operations, all refused.

**What it does not say:** *when* a program stops. A program that always stops would satisfy it. That stops happen only on overflow is tested, not proved.

## Results

| test | result |
|---|---|
| program by hand (sum, product, comparison), 166 inputs | 83 equal to Lean, 83 stops, exactly where the product is 2^64 or more |
| each operation alone, all pairs of 13 (`Nat`) or 14 (`Int`) edge values | 21 of 21 tests: exact result, or a stop exactly when it does not fit |
| random `Nat` programs | @NAT@ |
| random `Int` programs | @INT@ |
| ProofGen's own cases (structures, enums, narrow words) | 46 of 47; the same one fails as before (`Buf` field through projections) |

The random programs have values around 2^32, 2^63 and 2^64. A second evaluator, in Python, says for each input whether a number leaves the range; a stop without
that reason counts as an error. `leanchecker` replayed the lemmas and three programs. Axioms: the 3 standard ones.
Not run: ARM, x86, QEMU, `main_checks`.

**What the tool takes:** `+ - * / %`, `succ`, comparisons, literals, `toUInt64`/`toNat` and the narrow types, `x.length`, `min`/`max`, `match n with | 0 | k + 1`,
number fields in structures and `Option`, and recursion. Recursive defs get a hidden counter from 2^64 - 1 down (at 0: the stop). So recursion need not be on
the first parameter, or on a `Nat` at all: factorial, fib, gcd, log2 and Ackermann work.

**`Int`:** two's complement in one word, range -2^63 to 2^63 - 1. I chose it over sign plus magnitude because a number stays one word, zero has one form, and a
comparison costs the same as for `UInt64` (the compiler already turns `a + 2^63 < b + 2^63` into one signed comparison). The price is slower `*`, `/`, `%`. `/` and `%` follow Lean (the remainder is never negative), not the CPU.

## Costs

| instructions per operation | UInt64 | Nat | Int |
|---|--:|--:|--:|
| `+` | 16 | 61 | 90 |
| `*` | 16 | 79 | 319 |
| `-` | 16 | 45 | 90 |
| `/` | 19 | 19 | 115 |
| `%` | 16 | 16 | 140 |
| `if a < b` | 20 | 20 | 20 |

* Code per use: 56 bytes for a checked operation (a call), 72 to 84 for a plain one. Once per program: the stop 616 bytes, `Nat` `+` 256, `*` 620, `-` 220; all of `Int` with the above about 6 KB.
* A loop round costs 63 instructions instead of 27, because of the hidden counter.
* An overflow stop takes 58.7 million instructions: 0.47 s on `nanorun`. It needs between 16 and 24 MB of work memory; with less, the run stops with -1 instead.
* Proof: under 1 s for the example programs. The text check in the kernel took 17 s for 643 bytes.

## Where nano still differs from Lean (for MUST_FIX_NAT_64BIT.md)

Stops although Lean gives an answer:
1. Any intermediate `Nat` of 2^64 or more, even if the result is small: `(a * b) % 10`.
2. Any intermediate `Int` outside -2^63 .. 2^63 - 1. So a `Nat` from 2^63 on cannot become an `Int`.
3. A `let` that overflows but is never used. Lean's value does not need it; nano computes it.
4. Recursion deeper than the work memory allows (-1), or a loop of more than 2^64 - 1 rounds.

Refused at compile time, with a clear error:
5. A constant that does not fit. (An expression of constants only is computed exactly by Lean at compile time; only its value has to fit.)
6. Not supported yet: `^` with variables, `&&& ||| >>> <<<` on `Nat`, `for`, `match` on `Int`'s constructors, `length` of a `Buf` (write `(bsize b).toNat`).

## Trust

The tool and all files here are untrusted; Lean's kernel checks their output. `Cap.Ev` (CapEv.lean) is a proof device, generated by script from Nano/Expr/Correct.lean
with one extra side condition; no final statement mentions it. To believe a result, read `RightOrStops`, `CodeComputes` and the Spec/ and CleanStop definitions they use.

## Next

1. Owner: is the wording of `RightOrStops` right, and is this limit acceptable for a first release?
2. The text check has to scale (already open in TRIAL_PROOFGEN). It now matters for almost every program.
3. Merge NatGen.lean back into ProofGen.lean (about 470 diff lines); two copies will drift. If merged, `Ev` in Nano/ could take the capacity as a parameter, and
   the 1,144 generated lines go away.
4. Cheaper loops: drop the hidden counter where the recursion is already on a `Nat` that counts down.

To rerun, in `Testing/nattrial`: `lake build NatGen NatProgProof` (6 min the first time), then `./nprove.sh cases/Fact.lean`,
`./ops.py`, `./natfuzz.py 0 30`, `./intfuzz.py 0 30`, `./oldcases.py`, `./cost.py`, `./sab.sh`.
