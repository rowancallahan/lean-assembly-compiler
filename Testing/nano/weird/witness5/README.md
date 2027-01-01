# witness5: the owner's requested witness program

Record copy only - these three files build against `keep_round1_optionbuild` (new grammar: constructors with
fields) plus `Testing/membound/Sparse.lean`/`SparseParser.lean` (already present there), not against this
branch's own tree. Base: keep_round1_optionbuild commit `0f3df6668` (on top of `408d563f0`, which is where
`witness5.lean`/`witness5_proof.lean` are actually committed and pushed on that branch - see there for a
buildable checkout). Do not edit these copies; edit the originals on keep_round1_optionbuild and re-copy.

## witness5.lean
A ~25-line program the owner asked for: multiply, a match, a loop over the input, Option, and a type (struct)
with fields, all together. Byte 0 picks sum/product mode, byte 1 is a key, bytes 2.. are (key,val) pairs; the
first matching pair sets the running value, later ones combine with it by mode; 255 if none match.

Tested (not proved): compiled with the real self-hosted compiler (`B2.bin`) and run via `nanorun` on 294 inputs
up to 262 bytes (empty, 1-4 byte edge cases, overflow/truncation, random) - matches Lean's own `semrun_batch`
reference semantics exactly on every one.

## witness5_proof.lean
Proves acceptance at the REFERENCE front-end level (`pOf witness5Text = some p5Ref`, via `lexN`/`ds`/`refParse`/
`numOkP` - what `Program.run`/`srcRun` actually use) and two Sem-level building blocks (`entry_sem`, `apply_sem`,
the program's first two defs). No `sorry`; axioms are a subset of `{propext, Classical.choice, Quot.sound}`.

## witness5_proof2.lean
Proves `w5_parses : C.y16 ts5 = ser5` - the REAL array/heap-based parser (`Nano/Parser/Par1.lean`) accepts
witness5's tokens and produces the same AST the reference parser already proved, via the existing sparse-trie
re-encoding (`Testing/membound/Sparse.lean`/`SparseParser.lean`, built for the 4 existing named programs, reused
as-is - about 72s wall / 5.5-6GB peak). No `sorry`; axioms `[propext, Classical.choice, Quot.sound]`.

## What is still open
Full real-compiler acceptance (`mC witness5Text ≠ []`) is NOT established. The remaining pipeline stages
(`C.l10`/`C.s10` layout+lexer, `C.o41` ownership) have no sparse form; run directly in the kernel they OOM
(`C.l10` on witness5's 914-byte text: >13.6GB, killed after 74s; `C.o41` on witness5's own 394-word AST:
>13.6GB, killed after 63s - a small AST, so this is not a size problem for `o41` specifically). Shrinking
witness5 to 646 bytes (same 5 required features) did not fix `C.l10` either (7.9GB/53s there already). Closing
this needs new sparse re-encodings of `Nano/Lexer/Lay.lean` and `Nano/Ownership/Drop.lean`
(`gen_sparse.py`-style - `SparseParser.lean` alone is ~1,859 lines, so two more such files is a real undertaking),
not attempted here.

Also not attempted: the memory bound (`memoryNeeded c input ≤ 65536 + 64*input.length`, blocked on the same
missing real-compiler acceptance) and the Sem-level `scan`/`m` composition theorem (building on `entry_sem`/
`apply_sem` - doable by the same method, just "6 state slots, nested cases" more of it).

Proposed `Testing/membound/Clause.lean` addition (NOT applied - `Spec/` and `Clause.lean` are untouched
everywhere): sent to the coordinator as plain text in this session's transcript; ask if it needs to be
re-sent.
