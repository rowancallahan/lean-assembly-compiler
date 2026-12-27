# TRIAL_EXPORT: should structures come in through the text, or through Lean's own term?

Branch `keep_round1_trialexport`, base `keep_round1_final-green` @ c20cb515, 2026-12-26, Lean 4.35.0-rc3. Files: `Testing/trialexport/`.
Spec/, Nano/, Main/ and bridge/ are unchanged. **M** = measured here, **E** = my estimate.

**Superseded (owner's decision, 2026-12-27): nano stays usable without Lean, so structures come into nano's own front end.** The recommendation of route C below no longer
holds. Route C's tool stays as an optional check and as the test for that front end: TRIAL_PROOFGEN.md.

## Answer

**Take the per-program route (C) for structures, enums, `Option` and `do`. Keep the text route for programs without them, and
for nano itself.** Let Lean elaborate the program, let an untrusted tool turn Lean's term into plain nano text, and let Lean's
kernel check, for that program, that the plain text computes the user's own function. For the trial program this is done, structures
included, and the final theorem is about the user's `m`, not about a term nano says it means.

What was missing here: the two proofs were written by hand. The tool that writes them now exists: TRIAL_PROOFGEN.md.

## What was done

The program (`PtUser.lean`): a structure `Pt` with two `UInt64` fields; `bump` does `{ p with x := p.y + k }`; `walk` is a fuel loop
that carries a `Pt`; `m` builds one, runs the loop, updates it and prints both fields.

| step | what happens | trusted? |
|---|---|---|
| 1 | Lean elaborates; `leanexport` (part of the toolchain) writes the term: 1,120,179 bytes, 20,482 records (M) | Lean, as today |
| 2 | `ReadExport.lean` (prototype): structure = nested pair, projection = `Prod.casesOn` (D2/D3), loop read from Lean's `walk.eq_def`; gives nano's table, then nano text (742 bytes) with the existing `decProg` | **no**: a mistake makes step 3 fail |
| 3 | `PtProof.lean`: `emits` (nano's front end reads that text as that table) and `ev_m` (the table's value at every input is Lean's `m`) | Lean's kernel |
| 4 | the checked-in compiler `B2.bin` makes RISC-V code (1,736 bytes), run on `nanorun` | a **test**: 50 of 50 inputs equal Lean's `m`. For the code itself: the existing back-end theorem |

What Lean exports for `bump`: `fun p k => Pt.mk (HAdd.hAdd … (Pt.y p) k) (Pt.y p)`. The update is already gone and projections are
ordinary defs (`Pt.x := fun p => p.1`). A loop is stored as `Nat.brecOn`, so it must be read from its `eq_def` theorem.

**Proved** (3 standard axioms, replayed by `leanchecker`; no sorry, no native_decide):
* `PtProof.pt_correct`: any compiler with the owner's `CompileCorrect` that accepts the text gives code that finishes with `m input` in
  the output block. It has today's run conditions (`NoCap`, `StartCorrect`, enough memory). No structure encoding, `emitXs` or
  set-theory model appears in it.
* `Trial.nano_lean_main`: the same for any program, given the two facts of step 3.
* `SumProof.ev_m`: the step 3 fact for a second program: nested three-field structure, enum, `match`, `Option`, `do` in `Option` and `Id`.
  For this one `emits` was not proved, only run.

**How general the tool is** (M; accept cases of the two earlier prototypes, 50 inputs each): structures 11 of 13, enums 23 of 27 equal
Lean's output. None gave a wrong output. The 6 others stopped with an error: 3 `match` on a number, 1 `let` of a structure with only literal
fields (nano's text reader refuses it), 1 `match` on a constant, 1 namespace (my script, not the tool).

## Two problems found

1. **Checking the text in the kernel does not scale.** `emits` takes 20 s and 4.2 GB for 742 bytes, 53 s and 10.6 GB for 1.3 KB, and runs out
   of 15 GB at 2.4 KB (M). `ev_m` takes under 1 s. Starting from the parsed program instead of the text, the check takes 0.4 s (M). Ways out:
   cut the check into pieces, as `SrcLink` does for the compiler's own 194 KB text; or keep `emitXs src = .ok o` as something
   you run, which is what the headline does today.
   **Update: solved** (TRIAL_PROOFGEN.md): 10.9 KB takes 65 s and 3.1 GB.
2. **A `Buf` field used through projections is refused.** `{ p with b := bpush p.b p.a }` uses `p` twice, and nano's ownership check
   rejects that. The same function written with `match p with | ⟨a, b⟩ => …` works (M). The text prototype left this open too.

## The routes compared

| | A: structures in the text front end | B: nano reads the export, reader proved | C: per-program kernel check |
|---|---|---|---|
| new trusted definitions | 666 lines for structures, 368 for enums (M, prototypes), then more for `Option` and `do` | what an export means: about 400–600 lines (E) | **none** in the final theorem |
| code | lexer, layout, parser, typing, emitter, all in nano; today's lexer and parser are 44,600 lines with proofs (M) | a reader in nano, 1,000–1,500 lines (E) | tool: 284 lines (M), about 600 when finished (E) |
| proof | 4–8 weeks for structures and enums (E, from the prototype notes) | 6–10 weeks (E), plus 6–10 for con-leche to know the user's types (DECISIONS_TYPES A2) | general part 38 lines; about 75 lines per program by hand (M); a tool to write them 400–700 lines (E) |
| nano compiles itself without Lean | yes, but all fixpoints are regenerated | yes; one more nano program to maintain | yes, nothing changes. nano's own source stays plain |
| the user has to install | nothing (nano only) | Lean, to make the export | Lean, to translate and check. The compiled program needs neither |
| limits | nano's typing must match Lean's | a full export (1.12 MB) is over nano's 1 MiB input limit; cut to the program's own records it is 17 KB (M) | problem 1 above; a program whose proof fails gets no theorem |
| headline | same text, but "what the source means" includes the new translation | a companion about the export's term | a companion about **Lean's own `m`** |
| enums | 2–3 weeks more (E) | cheap once the reader exists | **works** (M) |
| `Option` | 1–2 weeks more (E) | cheap once the reader exists | **works** (M) |
| `do` in `Option` / `Id` | new rewriting rules, each trusted | needs unfolding rules, each trusted | **works** (M), and now `for i in [a:b]` |
| `Nat` / `Int` | no help | no help | no help: the back end has no such numbers. The tool refuses them (M) |
| recursive types | no help (needs memory work) | no help | no help |

The companion for C would say: *if nano's front end reads `src` as `o`, and Lean's kernel has checked that `o` computes `f`, then the code
compiled from `src` finishes with `f input`.* `nano_theorem` stays as it is.

**D2 and D3 stop being trust questions under C.** The pair encoding is still used, but the kernel checks it for each program.

## If both exist: which program uses which

* **Text:** nano's own source, and every program in today's language. No Lean needed.
* **Export:** programs with structures, enums, `Option` or `do`. The tool's output is ordinary nano text, so it can be checked in and later
  compiled without Lean.
* Drawback: nano alone cannot read a structure program. If that is a goal, A is still needed later; C does not block it.

## First three steps

**Update: steps 1 and 2 are done, and step 3 except the test in `main_checks`; see TRIAL_PROOFGEN.md.**

1. **A tool that writes the proof** (1–2 weeks, E). It walks Lean's term and nano's table together and gives one lemma per def, as in `PtProof` and
   `SumProof`. This is the real risk: stop and reconsider if it cannot redo both programs and the 34 passing cases by itself.
   `Cert/` already does this kind of generation for the compiler's own source, which has no structures.
2. **Make the text check scale** (3–5 days, E). Reuse the `SrcLink` pieces; target 10 KB of text within 8 GB.
3. **Make it a normal step** (3–4 days, E): the missing `match` and literal forms, one command from a Lean file to code and theorem, a test in
   `main_checks`, and your review of the companion's text.

The tool does not need the export file: inside Lean it can read the same terms directly. The file matters only for route B.

## To rerun

In `Testing/trialexport`: `lake build Nano.Expr.DecSpec Nano.Main.Prelude`, then `./run.sh PtUser.lean` (5 s), `./cases.py` (1 min),
`lake build PtProof SumProof` (6 min the first time, 5 GB). Not run: QEMU, ARM, x86, `main_checks` (no existing file changed).
The export format is lean4export's (Apache-2.0); it is read, no code was copied.
