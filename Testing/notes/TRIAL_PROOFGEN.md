# TRIAL_PROOFGEN: from a Lean file to code and a theorem

Follows TRIAL_EXPORT.md (route C). Branch `keep_round1_trialexport`, 2026-12-27, Lean 4.35.0-rc3. Files in `Testing/trialexport/`.
Spec/, Nano/, Main/, bridge/ are unchanged. All numbers are measured here unless marked E (estimate).

## Answer

**One command goes from a Lean file to nano text, code for RISC-V, ARM and x86-64, and a theorem**: `nanoc.sh USER.lean [OUTDIR]`. The file needs
`m : List UInt8 → List UInt8`. The theorem is about the user's own `m`; the report prints its statement in full.

**The earlier gap is closed.** The step "nano reads this text as this program" used to be an unproved hypothesis above 800 bytes. Lean's kernel now
checks it: 10.9 KB of text takes 65 s and 3.1 GB (the target was 10 KB within 8 GB).

**No wrong output has been found** in 5,874 random programs. What the tool cannot do is an error, and then there is no theorem.

## What is proved, and what is not

`nano.correct`: for every machine and every compiler that has the owner's `CompileCorrect`, if the compiler accepts the text, then on every input the code
ends with `m input` in the output block (conditions as in `nano_theorem`; the output must fit). `nano.correct_loaded` is the same for `CompileCorrectLoaded`,
the form of the ARM and x86-64 theorems. The wording (`CodeComputes` in `ProofLemmas.lean`) is a proposal for the owner.

Not proved:
* The report does not apply this to the three compiler theorems. They are in other Lean packages, so the reader joins them, as for RISC-V in the headline today.
* The three code files are made by running B2.bin on the C interpreter `nanorun`. That they are what the proved compiler returns is only tested: each
  file runs on 50 inputs and must equal Lean's `m` (RISC-V on `nanorun`, ARM on QEMU, x86-64 directly).
* One case keeps the old hypothesis: a hand-written nano text over 800 bytes with a `let` that ends at its line break instead of `;`. The theorem is then called
  `correct_if_read`, and the output says so. Text made by the tool always has the `;`.

Not trusted: the tool (1,469 lines), its lemmas and the fast text check (about 850 lines). Axioms: only the 3 standard ones, or the tool stops.
`leanchecker`, a separate check of the finished file, accepted all the results given to it, among them a 5.2 KB text and a `for` loop.

## Results

| set | proved | text check in the kernel |
|---|--:|--:|
| structures, enums, `Option`, `do`, narrow words (made text) | 46 of 47 | 47 of 47 |
| today's examples | 9 of 9 | 9 |
| today's kernels, and natural spellings nano accepts | 34 of 34 | 34 |
| probes nano accepts | 400 of 400 | not run on the final version |
| probes and natural spellings nano itself rejects (124) | 55 | not run |
| ordinary Lean forms (`forms.txt`) | 47 of 61 | not run |

* The one failure of the first row: a proof is made, but the compiler rejects the text (a `Buf` field used twice through projections; `match` works).
* Of the 69 failures in the 124, 33 are not valid Lean and 19 have no `m`; the other 17 are forms the tool refuses.
* The first row, `forms.txt` and the 55 also ran as code: equal to Lean on 50 inputs each. The probes and the 124 ran one small change before the final version.
* Time: about 3 s per program without the text check, 5 s with it, 33 s for the largest kernel through the whole command (28 defs). Most of the text check
  is the lexer (37 of the 65 s at 10.9 KB). Memory: 2 to 4 GB.

**How the text check became cheap.** Two of its twelve steps were slow. The layout check looked up each byte by walking the list from the start; it now reads
the text as one large number. The lexer and the layout check run in pieces, so memory is freed in between. The faster versions are proved equal to nano's own
for every text (`TextFast.lean`).

## Fuzzing (`pgfuzz.py`)

Random programs with structures, enums, sums, `Option`, `do`, all word types, (in the later runs) `for` loops, and literal-only operands. Each must end as "proved, and the RISC-V code
equals Lean on 12 inputs" or as a clear error.

| | programs |
|---|--:|
| run in all, on successive versions of the tool | 5,874 |
| proved and equal | 5,627 |
| proved, but another output | **0** |
| not valid Lean (the generator's fault) | 217 |
| the kernel refused the proof: bugs of the tool, no theorem | 12, all fixed |
| refused with a clear error | 6, 5 of them now work |
| proved, but B2 gives no code | 12 |

The last 2,500 programs ran on a version one small change before the final one: 2,401 proved and equal, 0 tool bugs. Not counted: one run that
I stopped after a minute because of a mistake in the tool (its own check for internal errors caught it; no wrong result). Why B2 gives no code for a few
programs is not examined; the one I looked at has a very large loop state. The command then says that the compiler rejects the text.

The kernel refusals had three causes: a decision procedure that no longer fitted its rewritten test, a mix-up in tests like `p ∨ p`, and the kernel starting to *run* the program while
comparing two forms of it. The last one is now removed at the root: each unfolding step has its own small theorem.

## Ordinary Lean: what works, what does not

Works, beyond structures and enums: `where` and `let rec`, `if let`, `let some x := … | …`, matches on several values, type classes and operator instances,
polymorphic defs, functions as arguments (named, `fun`, or using local variables, also in loops), derived `==` and `=`, `for i in [a:b]` with `break`, `continue` and
early `return`, `Int64` with `/ % abs`, `Except`, list literals.

| does not work | in `forms.txt` | what to write instead |
|---|--:|---|
| `Nat` arithmetic, a `Nat` as a word or an index | 3 | `UInt64` |
| the input as a list: `for b in x`, `foldl`, `map`, recursion on the list | 4 | `for i in [0:len' x]` and `rd x i.toUInt64` |
| `while` | 1 | a loop with a bound |
| `Int32`, `Fin` / `BitVec` | 2 | `Int64`, the `UInt` types |
| `match` on an `Int64` literal | 1 | `if a == 5` |
| `StateM` | 1 | pass the state |
| `Buf` field used twice through projections | 1 | `match` on the structure |
| a def whose only list parameter is the output so far | 1 | pass the input before it |

`foldl` and `for b in x` could only be proved for inputs below 2^64 bytes, because nano's index is a word; that needs a length condition in the statements.

Names: the text keeps the user's names for defs, parameters, fields and variables. A name that is taken or not legal gets a number or a suffix.

## Next

1. Owner: the wording of `CodeComputes`, and whether structures come in this way.
2. A package that joins `nano.correct` with the RISC-V compiler theorem, so that the result names a concrete machine (1–2 days, E).
3. A gate: the sets of the table take about 25 minutes with 2 jobs, so a fast subset for every change (1 day, E).
4. A faster lexer check (1–2 days, E); the list forms above (2–4 days, E).
