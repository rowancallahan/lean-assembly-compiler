# Fuel loops: `match` on the counter, and the counter at any place (design, not built)

`counter.patch` changes the specification only (parser, term emitter, two desugar stages, one new stage). The compiler does not follow it yet.

## What it would accept

    def f (a : UInt64) (n : Nat) (s : UInt64) : UInt64 :=     -- A: a match on the def's own counter
      match n with | 0 => s | k + 1 => f (a + 1) k (s + a)
    def f : UInt64 → Nat → UInt64 → UInt64                    -- B: the counter is not the first parameter
      | a, 0, s => s | a, k + 1, s => f (a + 1) k (s + a)

The predecessor `k` stays what it is today: the counter of the self-call, nothing else. Refused: the name `n` inside the arms, unless `k` is called `n` too.

* **A** is a rewrite of the token words into the clause form (`CtrSpec.lean`, 83 lines), before the `match` desugaring. Parser and all later stages stay as they are.
* **B** keeps the order of the source in the def's type and in the Lean term. Inside nano the counter stays slot 0 and the first child of a call, so code generators, `Sem`, the ownership check and the number rule do not change.
  Moving the counter to the front in the tokens instead is no way out: nano's term would then have another type than Lean's `f`.

## Tests of the patched specification against Lean

| | |
|---|---|
| `ctr_fuzz.py`, seeds 1 and 2: 5,000 programs, both forms, `fun`, pairs, buffers, inputs, step clause first, broken variants | 2,008 accepted, 0 wrong accepts, 0 wrong values |
| terms: seed 2 and the 7 new texts below | 1,213 programs, 2,552 defs, 0 different |
| 27 programs with a `let` in the counter argument (B changes the order of arguments there) | 24 accepted, 0 different |
| 3,252 fixed texts | 7 new, 0 lost |

## Cost and gain

| | A | B |
|---|---|---|
| fixed texts won | 5 | 2 more |
| ten programs of someone else (`NAT1.md`), each also needs other things | digitSum | powMod, only with A and B |
| specification lines | 83 new, 2 changed | about 80 new, 31 changed |
| compiler code, a guess | 6 to 8 KB | under 5 KB |
| proofs | one new file, guess 600 to 900 lines; `DsTok`, `SelfSrc`, `SrcFacts` | about 25 files that say "the counter is the first parameter": 12 of the parser, 5 in `Nano/Expr`, 11 in `bridge/`; the coverage theorem among them |

**Recommendation:** build A now. Do B together with `Nat`: `Nat` changes the same 25 files, because a counter is then an ordinary `Nat` parameter at any place.

## `>` in the desugaring (plan only, waits for the owner's decision on `Nat`)

Today `a > b` becomes `(a ^^^ M) < (b ^^^ M)`, M = 2^64 - 1. This keeps the operands in the order of the source, which the number rule needs. For a `Nat` it is wrong from 2^64 on, and a text can write the form itself.
Plan: the desugaring keeps the token `>`, the parser gives the test a code of its own (`.ite 5 a b`), and the code generators compare with the operands exchanged. `<=` is the negation of it, as today.
It touches the parser, `CmpTab`, `Sem`, the three code generators and the emitter with their proofs. It also removes two instructions per `>`. Not measured.
