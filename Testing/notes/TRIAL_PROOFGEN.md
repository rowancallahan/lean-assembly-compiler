# TRIAL_PROOFGEN: the tool that writes the per-program proof

Follows TRIAL_EXPORT.md (route C, first step). Branch `keep_round1_trialexport`, 2026-12-27, Lean 4.35.0-rc3. Files in `Testing/trialexport/`.
Spec/, Nano/, Main/, bridge/ are unchanged. All numbers are measured here unless marked E (estimate).

## Answer

**It works without help on the whole must-pass set.** For a Lean file with `m : List UInt8 → List UInt8`, the tool proves that nano's table for the
program computes Lean's own `m`. Lean's kernel checks every step; what the tool cannot do is an error, and no theorem is made.
`UInt8`, `UInt16`, `UInt32` and `Int64` also work this way, with no change to nano.

What it does not solve: for a text above 800 bytes, the step "nano's front end reads this text as this table" is a **hypothesis** of the theorem, not
a proof. That covers most of the kernels.

## Two modes (`prove.sh gen|check FILE`)

* **gen**: for structures, enums, `Option`, `do`, narrow words. The tool makes the nano text.
* **check**: for today's language. The user's text is the nano text. The table is the one nano's own front end reads, and the tool proves that it
  computes what Lean says the program means. A front-end mistake then shows up as a refusal for that program.

The theorem, for the program's text `src`: `Trial.CodeComputes src m`. In words: on every machine, every compiler with the owner's `CompileCorrect` that
accepts `src` gives code that finishes with `m input` in the output block (conditions as in `nano_theorem`, and the output must fit).
* text up to 800 bytes: `nano.correct : CodeComputes src m`
* longer: `nano.correct_if_read : emitXs src = .ok table → CodeComputes src m`

The wording of `CodeComputes` is a proposal for the owner.

## Results

| set | proved | failed | front-end check in the kernel |
|---|--:|--:|--:|
| gen: PtUser, SumUser, UInt32, UInt8/16, Int64 | 5 of 5 | 0 | 3 |
| gen: structure cases of the prototype | 13 of 13 | 0 | with enums and `Buf`: 39 of 42 |
| gen: enum cases of the prototype | 27 of 27 | 0 | see above |
| gen: structure with a `Buf` field | 1 of 2 | 1 | see above |
| check: examples | 9 of 9 | 0 | 9 |
| check: kernels | 28 of 28 | 0 | with natural: 6 of 34 |
| check: natural spellings nano accepts (6 of 14) | 6 of 6 | 0 | see above |
| check: probes nano accepts (400 of 516) | 400 of 400 | 0 | 399 |

* The one failure: `{ p with b := bpush p.b p.a }` on a `Buf` field. The proof is made, but the compiler B2 rejects the text.
* Every gen program that B2 accepts was also run: RISC-V code on `nanorun`, 50 inputs each, all equal to Lean's `m`.
* Time per program: median about 11 s (gen, examples), 6 s (probes), 1 s (kernels, where the text check is mostly left out); slowest 28 s. The kernel needs
  at most 1.1 s for the proof itself; the rest is mostly the text check. Peak memory 6.2 GB.
* The probes ran with the build before the last small changes (clearer refusals, a name filter); the one probe that failed then passes now. The other sets
  ran with the final tool.
* `leanchecker` replayed three of the results (PtUser, SumUser, UInt32). Axioms: the tool stops unless they are the 3 standard ones.

**Narrow words.** `x` is stored as `x.toUInt64`; `+ - * <<<` and narrowing conversions add one mask. Lean core has the needed lemmas; mine are about 50
lines. One program per type, not fuzzed. `Int64` `/ %` and shifts are refused. This helps programs that go through the tool; nano's own reader still
does not know these types.

## Does it catch mistakes?

* **Known front-end bug (commit 463d645d).** `match 5 - 7, b with | 0, 0 => 111 | _, _ => 222`: on input byte 0, that nano's code gives 222 and Lean gives 111.
  The tool, run on that commit, gives no theorem. On today's nano the text is rejected. Caution: on that old commit the tool also refuses a harmless program
  of the same shape (`match 5, b with …`), because its rules are for today's desugaring. So this refusal alone does not show that the tool tells the two apart;
  what rules out a false theorem is the kernel.
* **Self-test (`sab.py`)**: Lean gets a program with one token changed, nano the original. 60 programs: 48 not proved, 11 rejected by Lean itself, 1 proved, where
  the change has no effect (`a + 2^63` to `a - 2^63`).
* **Refused with a clear error (`refuse/`, 10 programs)**: `Nat` arithmetic, `Int`, `for`, recursive types, `if h : c` that uses `h`, `sorry`, `opaque`, `axiom`,
  `partial`, `implemented_by`.

## Trusted, untrusted

The tool (1,075 lines) and its lemmas (186 lines) are not trusted. A reader must believe: Lean's kernel; `CodeComputes` and the Spec/ definitions it uses;
`NoCap`; and, for longer texts, that `emitXs src = .ok table` was run, as for the headline today. That `B2.bin` is the compiler the theorem is about rests
on the existing self-hosting results, as before.

## Known limits

* Generated text is slower code than hand-written: each projection is a call, and some literals become a call of `nano_lit` (nano's reader takes a bare
  literal in a `let` for a `Nat`).
* A loop must recurse on a `Nat` fuel that is the first parameter.
* The rules for rewritten source forms are the ones of `terms_lemmas.lean`; a new desugaring needs a new lemma there, or programs that use it are refused.

## Next

1. Make the text check scale (3–5 days, E): cut it into pieces as `SrcLink` does. This removes the hypothesis.
2. A gate step for the must-pass set (1–2 days, E). The full set takes about 40 minutes with 2 jobs, so a fast subset is needed.
3. Owner: the wording of `CodeComputes`, and whether narrow words come in this way instead of through nano's front end.
